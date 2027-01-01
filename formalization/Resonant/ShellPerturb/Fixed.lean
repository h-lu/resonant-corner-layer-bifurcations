module
public import Resonant.ShellPerturb.Invariant

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}

variable {e₀ : E N ≃ₗᵢ[ℝ] E N}


lemma unit_unique (h₃ : 3 ≤ N) (hw : OnDegree l w) (hq : OnDegree l q) (he : br w q = 1) :
    w = q := by
  have hw' := hw.solid.reg.continuous
  have hq' := hq.solid.reg.continuous
  apply sub_eq_zero.mp
  apply Homogeneous.br_eq_zero h₃ (hw.solid.sub hq.solid)
  rw [br_sub (by omega) hw' hq' (hw'.sub hq'),br_comm w,br_comm q,br_sub (by omega) hw' hq' hw',
    br_sub (by omega) hw' hq' hq',br_comm q,he,hw.normalized,hq.normalized]
  ring

lemma lift_comp (g : E N ≃ₗᵢ[ℝ] E N) (f : Line) (q : Field N) :
    angularLift f (q ∘ g) = angularLift f q ∘ g := by
  ext x
  simp only [Function.comp_apply,angularLift,g.norm_map,g.map_smul]

lemma OnDegree.comp (hq : OnDegree l q) (S : System N h u f δ) (g : E N ≃ₗᵢ[ℝ] E N) :
    OnDegree l (q ∘ g) := by
  have hs : Solid l (q ∘ g) := by
    refine ⟨hq.solid.reg.comp g.contDiff,fun x => ?_,fun t x => ?_⟩
    · rw [← lap_comp,hq.solid.lap]
    simp only [Function.comp_apply,g.map_smul,hq.solid.scale]
  refine ⟨hs,?_⟩
  rw [← lift_inner S hs hs,lift_comp,pairing_comp,lift_inner S hq.solid hq.solid,hq.normalized]

lemma Approx.fixed (S : System N h u f δ)
    (ha : Approx (shell N) h u (S.val l) ε ψ (angularLift (S.state l) q) a)
    (hq : OnDegree l q) (he : ε < 1) (hψ : Axial ψ) :
    Harmonic.Fixed (pole N) q := by
  intro g hg
  suffices q ∘ g = q from fun x => congrFun this x
  have hw := hq.comp S g
  apply unit_unique S.dimension hw hq
  have ht := ha.pair S hq hw
  have hu : Same (shell N) ψ (ψ ∘ g) := fun _ hx => (hψ g hg _ hx).symm
  rw [lift_comp,pair_congr (geometry S.dim) hu (fun _ _ => rfl),pairing_comp,
    ha.pair S hq hq,hq.normalized] at ht
  exact mul_left_cancel₀ (show a ≠ 0 by linarith [(abs_le.mp ha.near).2]) ht.symm


end Corner.ShellPerturb
