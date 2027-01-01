module
public import Resonant.Surface.Test

@[expose] public noncomputable section
namespace Corner.Surface
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r s t a b c h C K ε δ : ℝ} {i j m : ℕ}

lemma swap (hd : Geometry d) (hD : Label d D) (T : Collar d) (ht : s < d.r₀)
    (hf : ContinuousOn f (d.tube D (slab s))) :
    (∫ x in d.tube D (slab s), f x) = ∫ t in slab s, slice d D f t := by
  have hk := Locality.label_compact hd hD
  have := Tube.finite hd hD.1
  have he : ∀ t ∈ slab s, |t| < T.R :=
    fun _ h => (abs_le.mpr h).trans_lt (ht.trans T.radius)
  rw [Tube.integral (I := slab s) hd T hk hD.1 isCompact_Icc he hf]
  exact integral_integral_swap (f := fun y t => Tube.weighted d f (y,t))
    (Tube.integrable_prod_on hd hk hD.1 isCompact_Icc (Tube.weighted_cont hd hD.1 hf))

lemma test (hd : Geometry d) (hD : Label d D) (T : Collar d) (ht : s < d.r₀)
    (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo (-s) s)
    (hx : ∀ y ∈ D, ContDiffAt ℝ 1 X y) (hp : ∀ y ∈ D, ⟪d.normal y,X y⟫ = 0) :
    (∫ t in slab s, χ t * slice d D (divergence (X ∘ T.π)) t) = 0 := by
  have hf : ContinuousOn (divergence (extend T D χ X)) (d.tube D (slab s)) :=
    fun _ _ => (div_cont (smooth_extend hd hD T ht hc hs hx).contDiffAt).continuousWithinAt
  refine Eq.trans ?_ ((swap hd hD T ht hf).symm.trans (zero hd hD T ht hc hs hx))
  apply setIntegral_congr_fun measurableSet_Icc
  intro t hr
  simp only [slice,← integral_const_mul]
  apply setIntegral_congr_fun (Locality.label_compact hd hD).measurableSet
  intro y hy
  simp only [Tube.weighted,divergence_at hd hD T hy ((abs_le.mpr hr).trans_lt ht) hc
    (hx _ hy) (hp _ hy)]
  ring

theorem flux (hd : Geometry d) (hD : Label d D) (T : Collar d)
    (hx : ∀ y ∈ D, ContDiffAt ℝ 1 X y) (hp : ∀ y ∈ D, ⟪d.normal y,X y⟫ = 0) :
    (∫ y in D, divergence (X ∘ T.π) y ∂area N) = 0 := by
  have ht := half_lt_self hd.tube.1
  rw [← slice_at_zero]
  refine slab_zero (half_pos hd.tube.1) (slice_cont hd hD ?_) fun χ hc hs =>
    test hd hD T ht hc hs hx hp
  rintro _ ⟨y,hy,t,hr,rfl⟩
  exact (div_cont (regular hd T (hD.1 hy) ((abs_le.mpr hr).trans_lt ht)
    (hx _ hy))).continuousWithinAt

end Corner.Surface
