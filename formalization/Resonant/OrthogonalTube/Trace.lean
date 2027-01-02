module
public import Resonant.OrthogonalTube.Cancellation

@[expose] public noncomputable section
namespace Corner.OrthogonalTube
open Set Filter Topology MeasureTheory JetPull
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N n : ℕ} {x y z v w u : E N} {f : Field N} {M : Cylinder}
  {a b c h r t φ s g J : ℝ} {τ : Bool} {p q d e : Slot} {X : Slot → E N} 
  {A B C : Slot → ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {F : Slot → Y}


lemma D_chain (hx : ContDiffAt ℝ ∞ X p) (hf : ContDiffAt ℝ ∞ f (X p)) (d) :
    D d (D d (f ∘ X)) p =
      Flatten.Hess f (X p) (D d X p) (D d X p) + fderiv ℝ f (X p) (D d (D d X) p) := by
  have hd := hx.differentiableAt (by simp)
  have hh := (hf.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ ∞)).differentiableAt (by simp)
  have ht := (D_smooth hx d).differentiableAt (by simp)
  have hl : ∀ᶠ x in 𝓝 (X p), DifferentiableAt ℝ f x :=
    ((hf.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h =>
      h.differentiableAt (by simp)
  have he : D d (f ∘ X) =ᶠ[𝓝 p] fun q => ((fderiv ℝ f ∘ X) q) (D d X q) := by
    filter_upwards [D_near hx,hx.continuousAt.eventually hl] with q hq h
    simp [D,fderiv_comp q h hq]
  rw [D_congr he d]
  rw [D,((hh.hasFDerivAt.comp p hd.hasFDerivAt).clm_apply ht.hasFDerivAt).fderiv]
  simp [Flatten.Hess,D,add_comm]

lemma D_first (hx : ContDiffAt ℝ ∞ X p) (hf : ContDiffAt ℝ ∞ f (X p)) (d) :
    D d (f ∘ X) p = fderiv ℝ f (X p) (D d X p) := by
  simp [D,fderiv_comp p (hf.differentiableAt (by simp)) (hx.differentiableAt (by simp))]

namespace Metric
variable (m : Metric τ A B X p)
include m

theorem lap (hf : ContDiffAt ℝ ∞ f (X p)) :
    (D R (fun q => vol τ A B q * D R (f ∘ X) q) p +
      D T (fun q => co τ A B q * D T (f ∘ X) q) p) / vol τ A B p +
      D P (D P (f ∘ X)) p / (B p)^2 = Lap f (X p) := by
  have hl := congrArg (fderiv ℝ f (X p)) m.cancel
  simp only [bend,map_add,map_smul,smul_eq_mul,map_zero] at hl
  have hc := hf.comp p m.smooth
  have hr := (D_smooth hc R).differentiableAt (by simp)
  have ht := (D_smooth hc T).differentiableAt (by simp)
  rw [D_mul m.dv hr,D_mul m.dc ht,D_chain m.smooth hf R,D_chain m.smooth hf T,
    D_chain m.smooth hf P,D_first m.smooth hf R,D_first m.smooth hf T,m.atPoint.trace]
  apply (mul_right_inj' m.vol_pos.ne').mp
  rw [mul_add,mul_div_cancel₀ _ m.vol_pos.ne']
  unfold co at hl ⊢
  ring_nf at hl ⊢
  linarith only [hl]
end Metric


end Corner.OrthogonalTube
