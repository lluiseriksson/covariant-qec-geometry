import Lake
open Lake DSL

package «covariant_qec_geometry» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «CovariantQECGeometry» where
  roots := #[`CovariantQECGeometry]
