
# ============================================================
# Tini-Oktavy — Reproducible Development Pipeline
# ============================================================
#
# PRINCIPLES:
# - Fully automated dependency synchronization.
# - Never update dependencies without declaration changes.
# - Preserve pinned dependency revisions.
# - Idempotent formatting, linting and building.
# - Fail immediately on every error.
# - Lockfiles and fingerprints belong in Git.
#
# DECLARATIONS:
#   flake.nix                    -> flake.lock
#   lakefile.toml + lean-toolchain -> lake-manifest.json
#
# GENERATED FINGERPRINTS:
#   .nix-declarations.sha256
#   .lake-declarations.sha256
#
# IMPORTANT:
# Every Lean dependency must specify an explicit revision.
# Never use an unpinned branch such as "main".
#
# ============================================================

default:
    #!/usr/bin/env fish

    function fail
        echo ""
        echo "ERROR: $argv"
        exit 1
    end

    echo "=================================================="
    echo " Tini-Oktavy — Reproducible Development Pipeline"
    echo "=================================================="

    # --------------------------------------------------------
    # 1. Validate project
    # --------------------------------------------------------

    echo ""
    echo "==> Checking project files"

    for file in flake.nix lean-toolchain lakefile.toml
        test -f $file; or fail "Missing project file: $file"
    end

    git rev-parse --show-toplevel >/dev/null 2>&1
    or fail "Project must be inside a Git repository"

    # --------------------------------------------------------
    # 2. Format Nix before calculating its fingerprint
    # --------------------------------------------------------

    echo ""
    echo "==> Formatting Nix"

    nixfmt flake.nix; or fail "Nix formatting failed"

    echo "==> Checking Nix formatting"

    nixfmt --check flake.nix; or fail "Nix formatting check failed"

    # --------------------------------------------------------
    # 3. Synchronize Nix dependencies only when necessary
    # --------------------------------------------------------

    echo ""
    echo "==> Checking Nix dependency declarations"

    set nix_hash (sha256sum flake.nix | string split ' ')[1]

    set nix_update true

    if test -f .nix-declarations.sha256
        set saved_hash (string trim < .nix-declarations.sha256)

        if test "$saved_hash" = "$nix_hash"; and test -f flake.lock
            set nix_update false
        end
    end

    if test "$nix_update" = true
        echo "==> Nix declarations changed; synchronizing lockfile"

        nix flake lock path:.
        or fail "Nix dependency synchronization failed"

        printf '%s\n' "$nix_hash" > .nix-declarations.sha256.tmp
        and mv .nix-declarations.sha256.tmp .nix-declarations.sha256
        or fail "Cannot save Nix fingerprint"
    else
        echo "Nix declarations unchanged; preserving pinned revisions"
    end

    # --------------------------------------------------------
    # 4. Synchronize Lean dependencies only when necessary
    # --------------------------------------------------------

    echo ""
    echo "==> Checking Lean dependency declarations"

    set lake_hash (sha256sum lakefile.toml lean-toolchain | sha256sum | string split ' ')[1]

    set lake_update true

    if test -f .lake-declarations.sha256
        set saved_hash (string trim < .lake-declarations.sha256)

        if test "$saved_hash" = "$lake_hash"; and test -f lake-manifest.json
            set lake_update false
        end
    end

    if test "$lake_update" = true
        echo "==> Lean declarations changed; synchronizing manifest"

        lake update --keep-toolchain
        or fail "Lean dependency synchronization failed"

        printf '%s\n' "$lake_hash" > .lake-declarations.sha256.tmp
        and mv .lake-declarations.sha256.tmp .lake-declarations.sha256
        or fail "Cannot save Lean fingerprint"
    else
        echo "Lean declarations unchanged; preserving pinned revisions"
    end

    # --------------------------------------------------------
    # 5. Nix linting
    # --------------------------------------------------------

    echo ""
    echo "==> Linting Nix"

    statix check flake.nix; or fail "Statix failed"
    deadnix flake.nix; or fail "Deadnix failed"

    # --------------------------------------------------------
    # 6. Validate development environment
    # --------------------------------------------------------

    echo ""
    echo "==> Validating Nix environment"

    nix flake check path:. --all-systems
    or fail "Nix flake validation failed"

    # --------------------------------------------------------
    # Lean formatting, linting and compilation
    # --------------------------------------------------------

    echo ""
    echo "==> Preparing Mathlib cache"

    lake exe cache get
    or fail "Mathlib cache preparation failed"

    echo ""
    echo "==> Checking Lean compilation"

    lake build
    or fail "Lean compilation failed"

    echo ""
    echo "==> Formatting Lean"

    lake exe lean-fmt format
    or fail "Lean formatting failed"

    echo ""
    echo "==> Checking Lean formatting"

    lake exe lean-fmt format --check
    or fail "Lean formatting verification failed"

    echo ""
    echo "==> Running Lean linter"

    lake exe lean-fmt check
    or fail "Lean linting failed"

    echo ""
    echo "==> Verifying final Lean build"

    lake build
    or fail "Final Lean build failed"

    echo ""
    echo "==> Running Tini-Oktavy"

    lake exe tini_oktavy
    or fail "Tini-Oktavy execution failed"

    # --------------------------------------------------------
    # 8. Prepare Mathlib cache
    # --------------------------------------------------------

    echo ""
    echo "==> Preparing Mathlib cache"

    lake exe cache get
    or fail "Mathlib cache preparation failed"

    # --------------------------------------------------------
    # 9. Build Lean project
    # --------------------------------------------------------

    echo ""
    echo "==> Building Lean"

    lake build
    or fail "Lean build failed"

    # --------------------------------------------------------
    # 10. Run application
    # --------------------------------------------------------

    echo ""
    echo "==> Running Tini-Oktavy"

    lake exe tini_oktavy
    or fail "Tini-Oktavy execution failed"

    # --------------------------------------------------------
    # 11. Final result
    # --------------------------------------------------------

    echo ""
    echo "=================================================="
    echo " Tini-Oktavy: ALL CHECKS PASSED"
    echo " Environment: reproducible"
    echo " Dependencies: synchronized"
    echo " Build: successful"
    echo "=================================================="
