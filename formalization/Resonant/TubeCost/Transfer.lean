module
public import Resonant.TubeCost.Point

@[expose] public noncomputable section
namespace Corner.TubeCost
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 520000
open Physical Outside Compression Velocity NormalGap RayForm
open SliceForm (tang tang_inner field size dot physical flat left right)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {u ψ p q : Field N} {U : Family N} {X Y : ℝ → E N} {χ η f g F G : Line}
  {v : Normal} {W : Coeff N} {r s t a b c h C B K M A L ε δ l R : ℝ} {i j m : ℕ}
open RayMoment (Row connection)
open TangentCost (trial)
variable {Q : ℝ} {F₀ : E N → Line}
open SliceForm (slice weighted_cont weak_cont decompose band_eq)
open RadialCost (potential diagonal radial)
open TangentCost (actual)
variable {P : Params} (H : Ready P v T D U W χ h)

def onTube (d : Data N) (p : Field N) (y : E N) := slice d y p

lemma onTube_int (hd : Geometry d) (hl : Label d D) (hp : ContinuousOn p d.closed) :
    IntegrableOn (onTube d p) D (area N) := SurfaceLift.integrated hd hl hp

lemma from_label (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hp : ContinuousOn p d.closed)
    (ho : ∀ y ∈ d.surface, y ∉ D → 0 ≤ slice d y p)
    (hf : ∀ x ∈ d.closed, x ∉ RefBuild.band d → 0 ≤ p x) :
    (∫ y in D, slice d y p ∂area N) ≤ ∫ x in d.Ω, p x := by
  have h₀ := hd.surface_compact.measurableSet
  have hD := (Locality.label_compact hd hl).measurableSet
  have hs : Label d d.surface := ⟨Subset.rfl,fun _ _ _ hz => connectedComponentIn_subset _ _ hz⟩
  have ht : 0 ≤ ∫ y in d.surface \ D, onTube d p y ∂area N :=
    setIntegral_nonneg (h₀.diff hD) fun _ hy => ho _ hy.1 hy.2
  rw [setIntegral_sdiff hD (onTube_int hd hs hp) hl.1] at ht
  have hb : RefBuild.band d ⊆ d.Ω :=
    fun x hx => (T.local_info x (RefBuild.band_region T hx)).1
  have hm := (RefBuild.band_compact hd).measurableSet
  have hr : 0 ≤ ∫ x in d.Ω \ RefBuild.band d, p x :=
    setIntegral_nonneg (hd.isOpen.measurableSet.diff hm) fun _ hx => hf _ (subset_closure hx.1) hx.2
  rw [setIntegral_sdiff hm (Counting.int hd hp) hb] at hr
  refine (sub_nonneg.mp ht).trans (le_trans (le_of_eq ?_) (sub_nonneg.mp hr))
  have hu := hp.mono (hb.trans subset_closure)
  rw [band_eq hd T] at hu ⊢
  exact (Tube.integral hd T hd.surface_compact Subset.rfl
    (show IsCompact (window d) from isCompact_Icc) (fun _ hr => short T hr) hu).symm

lemma trial_in (hv : Calibrated v) (hd : Geometry d) (T : Collar d) (hl : Label d D)
    (hs : Counting.Lower d U c C h) (hc : Cut χ d.r₀) (hp : Surface.C2 D p) (l : ℝ) :
    let u := trial v T D χ h p
    (∫ x in d.Ω, Virial.weak d U h l u u x) =
      ∫ y in D, slice d y (Virial.weak d U h l u u) ∂area N := by
  intro u
  have hu : ClassicalField d u := TangentCost.classical hv hd T hl hc hp h
  have hk := Tube.compact_image hd (Locality.label_compact hd hl) hl.1
    (show IsCompact (window d) from isCompact_Icc)
  have hz (x) (hx : x ∉ d.tube D (window d)) : Virial.weak d U h l u u x = 0 := by
    have he : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [hk.isClosed.isOpen_compl.eventually_mem hx] with z hz
      exact lift_out T hz
    have hg : gradient u x = 0 := by
      apply ext_inner_right ℝ
      intro e
      rw [inner_gradient_left,he.fderiv_eq]
      simp
    simp [Virial.weak,hg,he.eq_of_nhds]
  have ht := (weak_cont hs hu hu l).mono ((inside hd hl).trans subset_closure)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := d.Ω) (fun x hx => hz x (fun h => hx (inside hd hl h))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact Tube.integral hd T (Locality.label_compact hd hl) hl.1
    (show IsCompact (window d) from isCompact_Icc) (fun _ hr => short T hr) ht

lemma plus (hd : Geometry d) (hy : y ∈ d.surface) (hp : ContinuousOn p d.closed)
    (hu : ClassicalField d u) (a : ℝ) :
    slice d y (fun x => p x + a*(u x * u x)) =
      slice d y p + a * mass d y (trace d y u) := by
  have hi := win_int (weighted_cont hd hy hp)
  have hj := (mass_int (trace_local hd hy hu) y).const_mul a
  rw [slice,slice,mass,← integral_const_mul,← integral_add hi hj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  simp only [SliceForm.weighted,trace]
  ring

end Corner.TubeCost
