module
public import Resonant.Prescription.Bends
public import Resonant.Prescription.Cross

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}


variable {F : ℝ → ℂ → ℂ}

theorem Scale.diagram (h : Scale χ r a c η δ ε) (hd : Geometry d)
    (hH : 0 < H) (hs : s < r) (hb : Branches d D B M θ H r n χ.m χ.u)
    (hr : ∀ t : ℝ, |t| ≤ r → Readout χ F R t)
    (he : ∀ t : ℝ, |t| ≤ r → RootEstimates d H t L ε χ) :
    let P := chart χ F R c η δ
    Diagram d D B M θ H s c η δ a (accuracy a ε) n P ∧
    ∀ t : ℝ, |t| ≤ s → ∀ x, root c η δ t x →
      OnlyLevel d (timeH H t) (P.lift t x) (H^L/3) (P.level t x) := by
  refine ⟨⟨h.embeds hs hb.1,?_,fun hn => h.separation hn hH hs.le,?_,
    fun hp => h.curvature hp hr hb⟩,?_⟩
  · intro t ht
    have ht' := ht.trans hs.le
    have hm := h.mpos ht'
    obtain ⟨_,_,hu,hi⟩ := hb.2.1 _ ht'
    refine ⟨(hr _ ht').mid_reg,h.fact.smooth _ ht',h.pos ht',
      (h.fact.approx _ ht').trans ((half_le_self h.nonneg).trans (accuracy_le h.speed h.nonneg)),
      scaled_slice hm (fun _ => h.root_iff ht') hu,fun x hx => ?_⟩
    obtain ⟨hv,hv'⟩ := h.transport ht' (hr _ ht') (he _ ht') hx
    exact ⟨scaled_inertia hm (hi _ ((h.root_iff ht').mpr hx)),hv.1,hv'⟩
  · rintro rfl
    exact h.crossing hd hr hb.1
  intro t ht x hx
  have ht' := ht.trans hs.le
  exact (h.transport ht' (hr _ ht') (he _ ht') hx).1

end Corner.Prescription
