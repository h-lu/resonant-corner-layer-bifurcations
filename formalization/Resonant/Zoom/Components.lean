module
public import Resonant.Zoom.Labels

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



lemma same_component (hd : Geometry d) (hy : y ∈ d.surface) :
    ∀ᶠ z in 𝓝 y, z ∈ d.surface → z ∈ connectedComponentIn d.surface y := by
  obtain ⟨T⟩ := collar hd
  let S := ball y T.R
  have ht (z) (hz : z ∈ S) := T.local_info z
    ((infDist_le_dist_of_mem hy).trans_lt (mem_ball.mp hz))
  have hc : ContinuousOn T.π S := fun z hz => (ht _ hz).2.2.1.continuousAt.continuousWithinAt
  have hm : T.π '' S ⊆ d.surface := image_subset_iff.mpr fun z hz => (ht _ hz).2.2.2.1
  have ha : y ∈ T.π '' S := ⟨y,mem_ball_self (T.pos hd),(T.base hd hy).2⟩
  have hs := ((convex_ball y T.R).isPreconnected.image T.π hc).subset_connectedComponentIn ha hm
  filter_upwards [ball_mem_nhds y (T.pos hd)] with z hz he
  exact hs ⟨z,hz,(T.base hd he).2⟩

lemma label_iff (hD : Label d D') (hy : y ∈ d.surface)
    (hx : x ∈ connectedComponentIn d.surface y) : x ∈ D' ↔ y ∈ D' := by
  refine ⟨fun h => hD.2 x h ?_,fun h => hD.2 y h hx⟩
  rw [← connectedComponentIn_eq hx]
  exact mem_connectedComponentIn hy

lemma labels_finite (hd : Geometry d) : {D | Label d D}.Finite := by
  let S := fun y => {z | z ∈ d.surface → z ∈ connectedComponentIn d.surface y}
  obtain ⟨s,hs,hc⟩ := hd.2.2.2.2.2.1.elim_nhds_subcover S (fun _ hy => same_component hd hy)
  apply Set.Finite.of_injOn (f := fun D => D ∩ (s : Set (E N)))
    (t := (↑s : Set (E N)).powerset) (fun _ _ => inter_subset_right) _ s.finite_toSet.powerset
  intro D hD E hE h
  dsimp only at h
  ext x
  by_cases hx : x ∈ d.surface
  · obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hc hx)
    rw [label_iff hD (hs _ hy) (hxy hx),label_iff hE (hs _ hy) (hxy hx)]
    have he : y ∈ D ∩ (s : Set (Corner.E N)) ↔ y ∈ E ∩ (s : Set (Corner.E N)) := by rw [h]
    simpa [hy] using he
  exact iff_of_false (fun hm => hx ((show Label d D from hD).1 hm))
    (fun hm => hx ((show Label d E from hE).1 hm))

def chosen (d : Data N) (D : Set (E N)) (z : E N) :=
  D.Nonempty ∧ (D = d.surface ∨ infDist z D < infDist z (d.surface \ D))

lemma choice_near (hd : Geometry d) (hy : y ∈ d.surface) (hD : Label d D') :
    ∀ᶠ z in 𝓝 y, chosen d D' z ↔ y ∈ D' := by
  have hl := (same_component hd hy).mono fun z hz h => label_iff hD hy (hz h)
  have hdist (S : Set (E N)) (hne : S.Nonempty) (he : ∀ᶠ z in 𝓝 y, z ∉ S) :
      0 < infDist y S := (infDist_pos_iff_notMem_closure hne).mp
    fun h => (mem_closure_iff_frequently.mp h) he
  by_cases hn : D'.Nonempty
  · by_cases hm : y ∈ D'
    · by_cases hw : d.surface ⊆ D'
      · exact Eventually.of_forall fun z => iff_of_true ⟨hn,Or.inl (hD.1.antisymm hw)⟩ hm
      have hp := hdist _ (not_subset.mp hw |>.imp fun _ h => (show _ ∈ d.surface \ D' from h))
        (hl.mono fun z hz hz' => hz'.2 ((hz hz'.1).mpr hm))
      have he : infDist y D' < infDist y (d.surface \ D') := by rwa [infDist_zero_of_mem hm]
      filter_upwards [((continuous_infDist_pt D').continuousAt.eventually_lt
        (continuous_infDist_pt (d.surface \ D')).continuousAt he)] with z hz
      exact iff_of_true ⟨hn,Or.inr hz⟩ hm
    have hp := hdist D' hn (hl.mono fun z hz hz' => hm ((hz (hD.1 hz')).mp hz'))
    have he : infDist y (d.surface \ D') < infDist y D' := by
      rwa [infDist_zero_of_mem (show y ∈ d.surface \ D' from ⟨hy,hm⟩)]
    filter_upwards [((continuous_infDist_pt (d.surface \ D')).continuousAt.eventually_lt
      (continuous_infDist_pt D').continuousAt he)] with z hz
    exact iff_of_false (fun h => h.2.elim (fun e => hm (e.symm ▸ hy)) hz.not_gt) hm
  exact Eventually.of_forall fun z => iff_of_false (fun h => hn h.1) (fun h => hn ⟨y,h⟩)

lemma W_value (hd : Geometry d) (hD : Label d D') (hy : y ∈ d.surface) :
    W₀ v d D' y = fun s => (d.κ y)^(2/3:ℝ) *
      (if y ∈ D' then v.lower else v.upper) ((d.κ y)^(1/3:ℝ)*s) := by
  funext s
  unfold W₀
  have hz := (choice_near hd hy hD).self_of_nhds
  unfold chosen at hz
  simp only [hz]

lemma W_choice (hd : Geometry d) (hD : Label d D') (hy : y ∈ d.surface) :
    ∀ᶠ z in 𝓝 y, ∀ s, W₀ v d D' z s = (d.κ z)^(2/3:ℝ) *
      (if y ∈ D' then v.lower else v.upper) ((d.κ z)^(1/3:ℝ)*s) := by
  filter_upwards [choice_near hd hy hD] with z hz s
  unfold W₀
  unfold chosen at hz
  simp only [hz]

lemma View.stay (V : View l d a h y) (hd : Geometry d) (hD : Label d D') :
    ∀ᶠ i in l, a i ∈ D' ↔ y ∈ D' :=
  (V.center.and (V.tend.eventually (same_component hd V.base))).mono fun _ hi =>
    label_iff hD V.base (hi.2 hi.1)

end Corner.Zoom

