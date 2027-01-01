module
public import Resonant.SurfaceLift.Upper

@[expose] public noncomputable section
namespace Corner.SurfaceLift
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
open Surface (C2 Sheet grad energy Rep)
open Compression (lift lift_at lift_out inside lift_near)
variable {B : Sheet N} {A L M : ℝ} {ξ ζ : B.space} {v₁ v₂ : Space B.hd}

def size (d : Data N) (χ : Line) (y : E N) := ∫ t in window d, jac d y t * χ t ^ 2

lemma size_cont (hd : Geometry d) (hc : Cut χ d.r₀) : ContinuousOn (size d χ) d.surface := by
  intro y hy
  have he : ContDiffAt ℝ 2 (size d χ) y := by
    apply Compression.integrate_reg (F := fun z => jac d z.1 z.2 * χ z.2 ^ 2)
    exact fun t _ => (Compression.jac_reg hd hy t).mul
      (((hc.2.1.comp contDiff_snd).of_le (by simp)).contDiffAt.pow _)
  exact he.continuousAt.continuousWithinAt

lemma size_pos (hd : Geometry d) (hc : Cut χ d.r₀) (hy : y ∈ d.surface) : 0 < size d χ y := by
  obtain ⟨T⟩ := collar hd
  let F := fun t => jac d y t * χ t ^ 2
  have hi : IntegrableOn F (window d) volume :=
    ((Tube.jac_cont d y).mul (hc.2.1.continuous.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
  have hf : ∀ᵐ t ∂volume.restrict (window d), 0 ≤ F t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (window d) from measurableSet_Icc)] with t ht
    exact mul_nonneg (Tube.jac_pos hd T hy (short T ht)).le (sq_nonneg _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hf hi).mpr
  refine lt_of_lt_of_le ?_ (measure_mono (s := {t | χ t = 1} ∩ Ioo (-d.r₀) d.r₀) ?_)
  · have hn : {t | χ t = 1} ∩ Ioo (-d.r₀) d.r₀ ∈ 𝓝 0 :=
      inter_mem hc.2.2.1 (Ioo_mem_nhds (neg_neg_of_pos hd.tube.1) hd.tube.1)
    obtain ⟨O,hO,ho,hz⟩ := _root_.mem_nhds_iff.mp hn
    exact (ho.measure_pos volume ⟨_,hz⟩).trans_le (measure_mono hO)
  rintro t ⟨ht,hr⟩
  have hg : t ∈ window d := Ioo_subset_Icc_self hr
  have he : F t ≠ 0 := mul_ne_zero (Tube.jac_pos hd T hy (short T hg)).ne'
    (pow_ne_zero _ ((show χ t = 1 from ht).trans_ne one_ne_zero))
  exact ⟨he,hg⟩

lemma lower (hd : Geometry d) (hD : Label d D) (T : Collar d)
    (hc : Cut χ d.r₀) (hf : C2 D f) (ha : ∀ y ∈ d.surface, a ≤ size d χ y) :
    a * surfacePair D f f ≤ Pairing d (bump T D χ f) (bump T D χ f) := by
  have hu := (smooth hd hD T hc hf).continuous.continuousOn (s := d.closed)
  have he : ContinuousOn (fun x => bump T D χ f x * bump T D χ f x) d.closed := hu.mul hu
  rw [Pairing,of_tube hd hD T he
    (fun x hx => by rw [(out hd hD T hx χ f).self_of_nhds]; simp),surfacePair,← integral_const_mul]
  refine integral_mono_ae ((Surface.integral hd hD (hf.cont.mul hf.cont)).const_mul _)
    (integrated hd hD he) ?_
  filter_upwards [ae_restrict_mem (Locality.label_compact hd hD).measurableSet] with y hy
  refine (mul_le_mul_of_nonneg_right (ha y (hD.1 hy)) (mul_self_nonneg (f y))).trans_eq ?_
  rw [size,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [atR hD T hy (show t ∈ window d from ht)]
  ring

end Corner.SurfaceLift
