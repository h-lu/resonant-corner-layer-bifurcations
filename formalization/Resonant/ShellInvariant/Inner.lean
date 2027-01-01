module
public import Resonant.ShellInvariant.Collar

@[expose] public noncomputable section
namespace Corner.ShellInvariant
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}
variable {C : Collar ((shell N).mean p)} {B : Layout ((shell N).mean p)}

lemma lead (hd : Geometry ((shell N).mean p))
    (hw : Tube v ((shell N).mean p) (sphere N) C W) (hx : x ∈ region C) :
    W 0 x = v.lower := by
  rw [hw.lead,branch,ite_eq_left (show x ∈ C.π ⁻¹' sphere N from projected hx),unit_scale hd hx]
  ext s
  simp [scaled]

lemma step (hd : Geometry ((shell N).mean p))
    (hw : Tube v ((shell N).mean p) (sphere N) C W) (hx : x ∈ region C) (i : ℕ) :
    Corner.A v.lower (W (i+1) x) = source C.ρ (Lap p) W i x := by
  simpa only [act,lead hd hw hx,Data.mean] using hw.step i x hx

lemma tube_fixed (hv : Calibrated v) (hd : Geometry ((shell N).mean p))
    (hw : Tube v ((shell N).mean p) (sphere N) C W)
    (hf : Fixed g (region C) (Lap p)) (i : ℕ) : Fixed g (region C) (W i) := by
  have hg : MapsTo g (region C) (region C) := collar_map hd g
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro x hx
    cases i with
    | zero => rw [lead hd hw (hg hx),lead hd hw hx]
    | succ j =>
      have he := inner_rhs (region_open C) hg hf (coord_smooth C) (fixed_coord hd g)
        (j := j) (fun i _ => (hw.bound i).reg) fun i hi => ih i (Nat.lt_succ_of_le hi)
      have h := hw.bound (j+1)
      refine unshifted_unique hv.lower hv.no_zero (f := source C.ρ (Lap p) W j x)
        ((h.reg.slice (hg hx)).of_le (by simp)) (h.bound.growth (hg hx)) ?_
        ((h.reg.slice hx).of_le (by simp)) (h.bound.growth hx) (congrFun (step hd hw hx j))
      exact congrFun ((step hd hw (hg hx) j).trans (he x hx))

end Corner.ShellInvariant
