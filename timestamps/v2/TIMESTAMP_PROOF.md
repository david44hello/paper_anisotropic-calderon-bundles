# Cryptographic Timestamp Proof — paper_anisotropic-calderon-bundles (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_anisotropic-calderon-bundles (v2)`
- **Proof Package Generated:** `2026-12-23 03:29:22 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4c00eda4d16fa46f805deaa4e71c401b2cd054943c704218426dae942c0a7277`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:29:16 UTC** (signed by DigiCert, serial `0xA7695121AC1441EAEB70FA5B3279353F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:29 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `anisotropic_calderon_bundles_v2_frozen.pdf` | 838,021 | `11f19af0ea738e86021c7020f8bcc18440880dbc50e372a212ed4deb94c45ae2` |
| `anisotropic_calderon_bundles_v2.tex` | 165,181 | `73ba4e512ffee3d9e1594ccfea2bd440a917e3edab4d589832ff07723598915b` |
| `anisotropic_calderon_bundles_v2_source.zip` | 188,823 | `a56fa8e250b8725882b33d31a6b250f5b27fb42f3b194467d3951005d1ba6af9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4c00eda4d16fa46f805deaa4e71c401b2cd054943c704218426dae942c0a7277`) at **`2026-12-23 03:29:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `anisotropic_calderon_bundles_v2_frozen.pdf.tsr` certifies `anisotropic_calderon_bundles_v2_frozen.pdf` (SHA-256 `11f19af0ea738e86021c7020f8bcc18440880dbc50e372a212ed4deb94c45ae2`) at **`2026-12-23 03:29:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4c00eda4d16fa46f805deaa4e71c401b2cd054943c704218426dae942c0a7277`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:29 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `anisotropic_calderon_bundles_v2_frozen.pdf.ots` certifies `anisotropic_calderon_bundles_v2_frozen.pdf` (SHA-256 `11f19af0ea738e86021c7020f8bcc18440880dbc50e372a212ed4deb94c45ae2`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:29 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550683
- **GitHub:** https://github.com/david44hello/paper_anisotropic-calderon-bundles/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550683`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_anisotropic-calderon-bundles/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_anisotropic-calderon-bundles`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `anisotropic_calderon_bundles_v2_frozen.pdf` and `anisotropic_calderon_bundles_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
