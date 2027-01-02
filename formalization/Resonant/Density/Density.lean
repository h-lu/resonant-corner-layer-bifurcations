module
public import Resonant.Density.Apply

@[expose] public noncomputable section
namespace Corner.Density
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t H₀ C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}
open Common Crossing RankOne Isolate Recurrence
variable {G : Stage B} {F : Series B v₀ D H L A} {R : Regime ι} {S : ι → Stage B} {K : ℝ}


lemma series_for (hv : Calibrated v₀) (hD : Label B.d D) (hu : Reference v₀ B.d D U)
    (hi : Isolated B.d U H L A 2) (hr : r < B.d.r₀) (hp : p ∈ CollarMeans B.d D r) :
    ∃ F : Series B v₀ D H L A, F.p = p := by
  obtain ⟨V,hV⟩ := RefBuild.single_reference hv (Means.mean_geometry B.ok hp.1) (D := D) hD
  obtain ⟨hm,_⟩ := (Means.linked B.ok hD hr hp hu hV).isolated hv hi
  obtain ⟨F,hF,_⟩ := Series.exists_of_isolated B hp.1 hV hm
  exact ⟨F,hF⟩

theorem density (B : Base N) (hv : Calibrated v₀) (hD : Label B.d D)
    (hu : Reference v₀ B.d D U) (hi : Isolated B.d U H L A 2) (hr : r ∈ Ioo 0 B.d.r₀) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ s : ℝ in atTop, ∀ σ, dense B D r U H M s σ := by
  have hh := hi.1
  filter_upwards [exclusions B hv hD hh hr.1 L A] with M hM
  filter_upwards [hM,common_frame B hv hD hh L A,eventually_gt_atTop 1]
    with s he hf hs σ p hp n ε hε
  obtain ⟨F,rfl⟩ := series_for (B := B) hv hD hu hi hr.2 hp
  obtain ⟨C,hC,hn,hc⟩ := ((he σ).and ((OneSided.small B.d n hε).and
    (eventually_ge_atTop (↑(2*M):ℝ)))).exists
  have hl := Means.linked B.ok hD hr.2 hp hu F.ref
  apply Eventually.frequently
  filter_upwards [hC F,hf F,each_iff.mp (good B hv hD hh hr.1 L A) F,
      shorter hh hs,prepared hl hv hh M,(down hh).eventually hn,small_time hh,
      hh.2.2.eventually (Iic_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
      Series.down_one hh (Zoom.residual_value F.ref.2.1 (M:ℝ))]
    with i he hf hg hs hp' hn ht hsmall hb
  let G := atIndex F i
  let g := bumpAt r (F,i)
  have hg' : OneSided.Probe B.d D r (H i) g := hg.1
  have hq := hg'.perturb hp (H i^C * sign σ)
  refine ⟨trial G g σ (H i^C),hq,hn hg' _ ?_ F.p,outside (a := H i^L) (b := H i^A)
    (G := G) (σ := σ) (C := C) hg' hq.1 he ?_⟩
  · rw [abs_mul,sign_abs,mul_one,abs_of_pos (Real.rpow_pos_of_pos (hh.1 i) C)]
  intro t h
  rw [Real.rpow_one] at hs
  have ht' := h.trans hs.le
  obtain ⟨h₁,h₂⟩ := ht t ht'
  refine ⟨hp' t ht',h₂.trans ?_,power_inside (hh.1 _) hsmall hc h₁ σ,?_,hf t h⟩
  · change H i ≤ 1/2 at hsmall
    linarith only [hsmall]
  have hv' := hb t ht'
  rw [Real.rpow_natCast] at hv'
  exact hv'

end Corner.Density
