module
public import Resonant.Harmonic.Orthogonal

@[expose] public noncomputable section
namespace Corner.Harmonic
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}
open Physical Outside
variable {i j : Fin N} {F : E N →ₗ[ℝ] E N}
open Flatten
variable {m j₀ : ℕ} {w v₀ e₀ : E N} {F₀ G₀ : Field N}

def parameter (N : ℕ) := ((N:ℝ)-2)/2

lemma param_pos (hN : 3 ≤ N) : 0 < parameter N := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  unfold parameter; linarith

lemma pole_mem (hN : 1 ≤ N) : pole N ∈ sphere N := by
  let i : Fin N := ⟨N-1,by omega⟩
  have he : pole N = EuclideanSpace.single i (1:ℝ) := by
    ext j
    simp [pole,← Fin.val_inj,i]
  rw [unit_iff,he]
  simp

lemma Solid.deriv_cst (hp : Solid 0 p) (w : E N) : D p w = 0 := by
  have he : p = fun _ => p 0 := funext fun _ => hp.constant
  rw [he]
  ext
  simp [D]

def raiseOp (l : ℕ) (w : E N) (p : Field N) : Field N := fun x =>
  (2*(l+parameter N)*(axis w x * p x) - r2 x * D p w x) / (l+1:ℝ)

lemma raise_smooth (hp : ContDiff ℝ ∞ p) (l : ℕ) (w : E N) :
    ContDiff ℝ ∞ (raiseOp l w p) := by
  have hs : ContDiff ℝ ∞ (D p w) := contDiff_iff_contDiffAt.mpr
    (fun _ => Zoom.D_inf hp.contDiffAt _)
  exact ((contDiff_const.mul ((axis_reg w).mul hp)).sub (r2_reg.mul hs)).div_const _

lemma Solid.raise_scale (hp : Solid l p) (w : E N) (t : ℝ) (x : E N) :
    raiseOp l w p (t • x) = t^(l+1) * raiseOp l w p x := by
  have hr : r2 (t • x) = t^2 * r2 x := by
    rw [r2,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,r2]
  have ha : axis w (t • x) = t * axis w x := real_inner_smul_right ..
  rw [raiseOp,raiseOp,hr,ha,hp.scale]
  cases l with
  | zero => rw [hp.deriv_cst]; simp; ring
  | succ l => rw [(hp.lower w).scale,pow_succ _ (l+1),pow_succ]; ring

lemma Solid.other_lap (hp : Solid l p) (w x : E N) :
    Lap (fun y => r2 y * D p w y) x = 4*(l+parameter N)*D p w x := by
  cases l with
  | zero =>
    rw [hp.deriv_cst]
    simp [Lap,InnerProductSpace.laplacian_const]
  | succ l =>
    rw [(hp.lower w).r2_lap]
    unfold parameter
    push_cast
    ring

lemma Solid.raise_lap (hp : Solid l p) (w x : E N) :
    Lap (raiseOp l w p) x = 0 := by
  let u := fun y => axis w y * p y
  let v := fun y => r2 y * D p w y
  have hu : ContDiffAt ℝ 2 u x := ((axis_reg w).mul hp.reg).contDiffAt.of_le (by simp)
  have hv : ContDiffAt ℝ 2 v x :=
    (r2_reg.contDiffAt.mul (Zoom.D_inf hp.reg.contDiffAt w)).of_le (by simp)
  let c := 2*(l+parameter N)
  have hc : ContDiffAt ℝ 2 (fun y => c * u y) x := contDiffAt_const.mul hu
  rw [show raiseOp l w p = fun y => ((l:ℝ)+1)⁻¹ * (((fun z => c*u z) - v) y) by
    funext y; rw [inv_mul_eq_div]; rfl,Zoom.lap_mul (f := (fun z => c*u z) - v) _ (hc.sub hv)]
  have he := hc.laplacian_sub hv
  change Lap ((fun z => c*u z) - v) x = Lap (fun z => c*u z) x - Lap v x at he
  rw [he,Zoom.lap_mul c hu,show Lap u x = _ from hp.axis_lap x w,
    show Lap v x = _ from hp.other_lap w x]
  unfold c
  ring

lemma Solid.raise (hp : Solid l p) (w : E N) : Solid (l+1) (raiseOp l w p) :=
  ⟨raise_smooth hp.reg _ _,hp.raise_lap w,hp.raise_scale w⟩

end Corner.Harmonic
