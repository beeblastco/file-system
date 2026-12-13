//! POSIX ACLs in the `system.posix_acl_*` attributes the kernel reads and writes, for what a new
//! inode inherits from its directory's default ACL. The kernel checks access with them.

pub const ACCESS: &[u8] = b"system.posix_acl_access";
pub const DEFAULT: &[u8] = b"system.posix_acl_default";
const GROUP_OBJ: u16 = 0x04;
const MASK: u16 = 0x10;
const OTHER: u16 = 0x20;
const USER_OBJ: u16 = 0x01;
const VERSION: u32 = 2;

/// One ACL entry: tag, permission bits, user or group id.
type Entry = (u16, u16, u32);

/// Attributes a new inode inherits, by name.
pub type Inherited = Vec<(&'static [u8], Vec<u8>)>;

/// What a new inode with `mode` inherits from its directory's default ACL, as the kernel's
/// `posix_acl_create` does: its mode, and the attributes to give it (an access ACL when the
/// mode bits alone cannot say it; a directory also keeps the default ACL). None for an ACL
/// that does not parse.
pub fn inherit(default: &[u8], mode: u32, dir: bool) -> Option<(u32, Inherited)> {
    let mut entries = parse(default)?;
    let (mut owner, mut group, mut other) = (0, 0, 0);
    let has_mask = entries.iter().any(|(tag, ..)| *tag == MASK);
    for (tag, perm, _) in &mut entries {
        let bits = match *tag {
            USER_OBJ => (mode >> 6) & 7,
            OTHER => mode & 7,
            MASK => (mode >> 3) & 7,
            GROUP_OBJ if !has_mask => (mode >> 3) & 7,
            _ => continue,
        };
        *perm &= bits as u16;
        match *tag {
            USER_OBJ => owner = *perm,
            OTHER => other = *perm,
            _ => group = *perm,
        }
    }
    let mode = (mode & !0o777) | u32::from(owner) << 6 | u32::from(group) << 3 | u32::from(other);
    let mut inherited = Vec::new();
    if entries.len() > 3 {
        inherited.push((ACCESS, encode(&entries)));
    }
    if dir {
        inherited.push((DEFAULT, default.to_vec()));
    }

    Some((mode, inherited))
}

fn encode(entries: &[Entry]) -> Vec<u8> {
    let mut bytes = VERSION.to_le_bytes().to_vec();
    for (tag, perm, id) in entries {
        bytes.extend(tag.to_le_bytes());
        bytes.extend(perm.to_le_bytes());
        bytes.extend(id.to_le_bytes());
    }

    bytes
}

fn parse(bytes: &[u8]) -> Option<Vec<Entry>> {
    let (version, rest) = bytes.split_first_chunk::<4>()?;
    if u32::from_le_bytes(*version) != VERSION || rest.len() % 8 != 0 {
        return None;
    }
    let entries = rest.chunks_exact(8).map(|entry| {
        let tag = u16::from_le_bytes([entry[0], entry[1]]);
        let perm = u16::from_le_bytes([entry[2], entry[3]]);

        (
            tag,
            perm,
            u32::from_le_bytes([entry[4], entry[5], entry[6], entry[7]]),
        )
    });

    Some(entries.collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inherit_masks_the_default_acl_with_the_mode() {
        let user = 0x02;
        let default = encode(&[
            (USER_OBJ, 7, u32::MAX),
            (user, 7, 1234),
            (GROUP_OBJ, 5, u32::MAX),
            (MASK, 7, u32::MAX),
            (OTHER, 5, u32::MAX),
        ]);
        let (mode, inherited) = inherit(&default, 0o100644, false).unwrap();
        assert_eq!(mode, 0o100644);
        let access = parse(&inherited[0].1).unwrap();
        assert_eq!(inherited[0].0, ACCESS);
        assert_eq!(access[1], (user, 7, 1234));
        assert_eq!(access[3], (MASK, 4, u32::MAX));
        let (mode, inherited) = inherit(&default, 0o40777, true).unwrap();
        assert_eq!(mode, 0o40775);
        assert_eq!(inherited[1], (DEFAULT, default.clone()));
        let plain = encode(&[(USER_OBJ, 6, 0), (GROUP_OBJ, 4, 0), (OTHER, 0, 0)]);
        assert_eq!(inherit(&plain, 0o666, false).unwrap(), (0o640, Vec::new()));
        assert_eq!(inherit(b"bad", 0o666, false), None);
    }
}
