module
public import Resonant.SurfacePDE.Equation

@[expose] public noncomputable section
namespace Corner.SurfacePDE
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
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TauCeti TauCeti.PDE
open Flatten (Endo asMatrix op_matrix euclid metric near_bounds)
open Elliptic (Mat Form)
open SurfaceSpec (DataSet μ)
open SurfaceLift (bump Chain Couple)
open Locality (band strip strip_compact strip_sub strip_domain band_sub band_open)
variable {T₀ : Collar B.d} {s : DataSet B a V ρ} {u₀ : Space B.hd}
variable (Z : Zone B T₀ χ)
open scoped Distributions

namespace Zone

abbrev slab := strip B.d B.D (Z.r/2)

lemma smaller : Z.slab ⊆ Z.O := strip_sub (half_lt_self Z.pos)
lemma slab_sub : Z.slab ⊆ Z.K := Z.smaller.trans Z.sub
lemma slab_dom : Z.slab ⊆ B.d.Ω := Z.smaller.trans (show (Z.O : Set (E N)) ⊆ B.d.Ω from Z.domain)
lemma slab_cp : IsCompact Z.slab := strip_compact B.hd B.label _
lemma half {t : ℝ} (ht : t ∈ Icc (-(Z.r/2)) (Z.r/2)) : t ∈ Z.I :=
  abs_le.mp ((abs_le.mpr ht).trans (half_lt_self Z.pos).le)

lemma mass_ct (hq : Smooth B.D q) : ContinuousOn (mass T₀ q) Z.slab :=
  fun _ hx => (Z.smooth hq (Z.slab_sub hx)).2.continuousAt.continuousWithinAt

lemma mean (hq : Smooth B.D q) (hg : ContinuousOn g Z.slab) :
    (∫ x in Z.slab, mass T₀ q x * g x) =
      surfacePair B.D q (average B.d (Z.r/2) g) := by
  refine (Tube.integral B.hd T₀ B.compact B.label.1
    (show IsCompact (Icc (-(Z.r/2)) (Z.r/2)) from isCompact_Icc)
    (fun _ ht => short T₀ (Z.win (Z.half ht))) ((Z.mass_ct hq).mul hg)).trans ?_
  refine setIntegral_congr_fun B.measurable fun y hy => ?_
  rw [average,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hm := B.label.1 hy
  have hr := short T₀ (Z.win (Z.half ht))
  obtain ⟨hρ,hπ⟩ := T₀.inverse _ hm _ hr
  have hj := (Tube.jac_pos B.hd T₀ hm hr).ne'
  rw [Pi.mul_apply,mass,hρ,hπ,traceAt]
  field_simp

lemma pairing (hq : Smooth B.D q) : ∃ v : H B.d, ∀ (u : Space B.hd) (g : Field N),
    ContinuousOn g Z.slab → ⇑(J B.hd u) =ᵐ[volume.restrict Z.slab] g →
    ⟪v,J B.hd u⟫ = surfacePair B.D q (average B.d (Z.r/2) g) := by
  have hm := Z.slab_cp.measurableSet
  have hi : MemLp (Z.slab.indicator (mass T₀ q)) 2 (volume.restrict B.d.Ω) := by
    rw [memLp_indicator_iff_restrict hm.nullMeasurableSet,Measure.restrict_restrict_of_subset Z.slab_dom]
    exact (memLp_two_iff_integrable_sq_norm ((Z.mass_ct hq).aestronglyMeasurable hm)).mpr
      (((Z.mass_ct hq).norm.pow 2).integrableOn_compact Z.slab_cp)
  refine ⟨hi.toLp _,fun u g hg hu => ?_⟩
  rw [Physical.inner_ae hi.coeFn_toLp (W := J B.hd u) EventuallyEq.rfl,Pairing,← Z.mean hq hg]
  simp_rw [← Set.indicator_mul_left]
  rw [setIntegral_indicator hm,inter_eq_right.mpr Z.slab_dom]
  exact integral_congr_ae (hu.mono fun x hx => congrArg (mass T₀ q x * ·) hx)

lemma on_core (f : Field N) (q : Field N) :
    surfacePair B.D q (average B.d (Z.r/2) (bump T₀ B.D χ f)) =
    Z.r * surfacePair B.D q f := by
  unfold surfacePair
  rw [← integral_const_mul]
  refine setIntegral_congr_fun B.measurable fun y hy => ?_
  have h : average B.d (Z.r/2) (bump T₀ B.D χ f) y =
      ∫ _ in Icc (-(Z.r/2)) (Z.r/2), f y :=
    setIntegral_congr_fun measurableSet_Icc fun t ht => Z.read hy (Z.half ht) f
  rw [h,setIntegral_const,Real.volume_real_Icc,smul_eq_mul,max_eq_left (by linarith [Z.pos])]
  ring
end Zone

end Corner.SurfacePDE
