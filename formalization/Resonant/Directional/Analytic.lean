module
public import Resonant.Directional.Invert

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away RankOne
variable {ι X Y Z W : Type} [TopologicalSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {R : Regime ι} {D : ι → Set X} {τ : X → ℝ} {n k : ℕ}
  {f g : ι → ℝ → X → ℝ → Y} {u : ι → ℝ → X → ℝ → Z}


lemma Jets.map (h : Jets R D τ n f) {G : Y → Z} {y : Y} (hg : ContDiffAt ℝ ω G y)
    (ht : Tendsto (start (obs τ f)) (across R D).l (𝓝 y)) :
    Jets R D τ n (fun i a x t => G (f i a x t)) := by
  induction n generalizing Z with
  | zero =>
    refine zero ?_ (h.base.map hg ht)
    have hs := h.base.stable (P := fun _ y => ContDiffAt ℝ ω G y)
      (ht.eventually (eventually_eventually_nhds.mpr (hg.eventually (by simp))))
    filter_upwards [h.reg,hs] with i hi hj
    filter_upwards [hi,hj] with a ha hb x hx
    exact ContDiffAt.comp (f := f i a x) (τ x) ((hb x hx).of_le le_top) (ha x hx)
  | succ n ih =>
    apply (ih h.down hg).build
    have hd := ih h.down (hg.fderiv_right (m := ω) (by simp))
    apply (hd.app h.next).congr
    have hs := h.base.stable (P := fun _ y => ContDiffAt ℝ ω G y)
      (ht.eventually (eventually_eventually_nhds.mpr (hg.eventually (by simp))))
    filter_upwards [h.reg,hs] with i hi hj
    filter_upwards [hi,hj] with a ha hb x hx
    filter_upwards [nearby (ha x hx),(ha x hx).continuousAt.eventually
      ((hb x hx).eventually (by simp))] with t ht he
    exact ((he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ ht.hasDerivAt).deriv

variable {S : Type} [TopologicalSpace S] {E : ι → Set S} {σ : S → X}

omit [TopologicalSpace X] [TopologicalSpace S] in
lemma pull_across (hσ : ∀ᶠ i in R.l, MapsTo σ (E i) (D i)) :
    Tendsto (fun z : ι × S => (z.1,σ z.2)) (across R E).l (across R D).l := by
  intro s hs
  apply over_iff.mpr
  filter_upwards [hσ,over_iff.mp (show ∀ᶠ z in (across R D).l, z ∈ s from hs)] with i hi hh x hx
  exact hh _ (hi hx)

lemma One.pull {v : ι → ℝ → X → Y} (h : One R D v)
    (hs : ∀ᶠ i in R.l, IsCompact (E i)) (hc : Continuous σ)
    (hσ : ∀ᶠ i in R.l, MapsTo σ (E i) (D i)) :
    One R E (fun i a x => v i a (σ x)) := by
  refine ⟨hs,?_,?_,RankOne.pull (u := start v) h.val (pull_across hσ) (fun _ => rfl),
    RankOne.pull (u := rate v) h.var (pull_across hσ) (fun _ => rfl)⟩
  · exact (h.cont.and hσ).mono fun _ hi => hi.1.comp hc.continuousOn hi.2
  · filter_upwards [h.first,hσ] with i hi hh
    apply of_remainder
    intro ε hε
    exact (hi.2 ε hε).mono fun _ ha _ hx => ha _ (hh hx)

lemma Jets.pull (h : Jets R D τ n f)
    (hs : ∀ᶠ i in R.l, IsCompact (E i)) (hc : Continuous σ)
    (hσ : ∀ᶠ i in R.l, MapsTo σ (E i) (D i)) :
    Jets R E (fun x => τ (σ x)) n (fun i a x => f i a (σ x)) := by
  refine ⟨?_,fun k hk => (h.each k hk).pull hs hc hσ⟩
  filter_upwards [h.reg,hσ] with i hi hh
  exact hi.mono fun _ ha _ hx => ha _ (hh hx)

end Corner.Directional
