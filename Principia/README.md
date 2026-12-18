# Formalization architecture

One repository will cover all three volumes. These directories currently serve as navigation and planned module boundaries, not a new build layout.

- [Foundations](Foundations/README.md)
- [Volume I](VolumeI/README.md)
- [Volume II](VolumeII/README.md)
- [Volume III](VolumeIII/README.md)

**Preserve the active comparator contract:** `Calculus.lean`, `Challenge.lean`, `Solution.lean`, `lakefile.toml`, `formalization.yaml`, `comparator.json` and `verify.sh` remain at root. Principia's external verification requires standalone challenge/solution modules and byte-identical calculus prefixes. Move or split implementation modules only after a separately reviewed migration preserves that contract, all existing Lean names, and a passing negative control.
