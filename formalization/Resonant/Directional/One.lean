module
public import Resonant.Directional.Compose
public import Resonant.Germ.Small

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
  {R : Regime ι} {D : ι → Set X} {f g : ι → ℝ → X → Y} {u : ι → ℝ → X → Z}
  {C : ℝ}


def vel (f : ι → ℝ → X → Y) (i : ι) (x : X) := deriv (fun a => f i a x) 0
def start (f : ι → ℝ → X → Y) (z : ι × X) := f z.1 0 z.2
def rate (f : ι → ℝ → X → Y) (z : ι × X) := vel f z.1 z.2

/-- The modulus of the first variation is local to each index. Both polynomial
estimates use one common filter over all observation points. -/
structure One (R : Regime ι) (D : ι → Set X) (f : ι → ℝ → X → Y) : Prop where
  compact : ∀ᶠ i in R.l, IsCompact (D i)
  cont : ∀ᶠ i in R.l, ContinuousOn (f i 0) (D i)
  first : ∀ᶠ i in R.l, UniformFirst (D i) (f i) (vel f i)
  val : Cost (across R D) false (start f)
  var : Cost (across R D) false (rate f)

namespace One

lemma mk' (hs : ∀ᶠ i in R.l, IsCompact (D i))
    (hc : ∀ᶠ i in R.l, ContinuousOn (f i 0) (D i))
    (hv : ∀ᶠ i in R.l, ∃ v, UniformFirst (D i) (f i) v)
    (ha : Cost (across R D) false (start f))
    (hb : Cost (across R D) false (rate f)) : One R D f := by
  refine ⟨hs,hc,?_,ha,hb⟩
  filter_upwards [hv] with i hi
  obtain ⟨v,hd⟩ := hi
  apply of_remainder
  intro ε hε
  filter_upwards [hd.2 ε hε] with a ha x hx
  rw [vel,(hd.1 x hx).deriv]
  exact ha x hx

lemma of_first (hs : ∀ᶠ i in R.l, IsCompact (D i))
    (hc : ∀ᶠ i in R.l, ContinuousOn (f i 0) (D i))
    (hC : 0 < C) (hb : ∀ᶠ i in R.l, FirstBound (D i) (f i) (C * R.h i^(-C))) :
    One R D f := by
  have hr : Rate (across R D) false (fun z => C * R.h z.1^(-C)) :=
    Variation.Growth.power (across R D).scale hC _
  refine mk' hs hc (hb.mono fun _ hi => ?_) (Cost.of_le hr (over_iff.mpr ?_))
    (Cost.of_le hr (over_iff.mpr ?_))
  · obtain ⟨v,hd,_⟩ := hi
    exact ⟨v,hd⟩
  · filter_upwards [hb] with i hi x hx
    obtain ⟨v,_,he⟩ := hi
    exact (he _ hx).1
  · filter_upwards [hb] with i hi x hx
    obtain ⟨v,hd,he⟩ := hi
    change ‖deriv (fun a => f i a x) 0‖ ≤ _
    rw [(hd.1 x hx).deriv]
    exact (he _ hx).2

lemma out (h : One R D f) :
    ∃ C > (0 : ℝ), ∀ᶠ i in R.l, FirstBound (D i) (f i) (C * R.h i^(-C)) := by
  obtain ⟨c,hc,he⟩ := Variation.Growth.finish (h.val.prod h.var) (across R D).scale
  refine ⟨c,hc,?_⟩
  filter_upwards [h.first,over_iff.mp he] with i hi hh
  refine ⟨vel f i,hi,fun x hx => ?_⟩
  have h₁ := hh x hx
  rw [Prod.norm_def] at h₁
  exact max_le_iff.mp h₁

lemma bounded (h : One R D f) : ∀ᶠ i in R.l, ∃ b, FirstBound (D i) (f i) b := by
  obtain ⟨c,_,hc⟩ := h.out
  exact hc.mono fun _ hi => ⟨_,hi⟩

lemma tends (h : One R D f) :
    ∀ᶠ i in R.l, ∀ x ∈ D i, Tendsto (Function.uncurry (f i)) (near (D i) x) (𝓝 (f i 0 x)) := by
  filter_upwards [h.cont,h.bounded] with i hc hb x hx
  exact tend hb.choose_spec (hc _ hx)

lemma stable (h : One R D f) {P : ι → Y → Prop}
    (hp : ∀ᶠ z in (across R D).l, ∀ᶠ y in 𝓝 (start f z), P z.1 y) :
    ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), ∀ x ∈ D i, P i (f i a x) := by
  filter_upwards [h.compact,h.tends,over_iff.mp hp] with i hs ht hi
  exact tube hs fun x hx => (ht x hx).eventually (hi x hx)

lemma diff (h : One R D f) :
    ∀ᶠ z in (across R D).l, HasDerivAt (fun a => f z.1 a z.2) (rate f z) 0 :=
  over_iff.mpr (h.first.mono fun _ hi => hi.1)

lemma prod (h : One R D f) (h' : One R D u) :
    One R D (fun i a x => (f i a x,u i a x)) := by
  refine mk' h.compact ?_ ?_ (h.val.prod h'.val) ((h.var.prod h'.var).congr ?_)
  · exact (h.cont.and h'.cont).mono fun _ hi => hi.1.prodMk hi.2
  · exact (h.first.and h'.first).mono fun _ hi => ⟨_,pair_first hi.1 hi.2⟩
  · exact (h.diff.and h'.diff).mono fun _ hi => (hi.1.prodMk hi.2).deriv

end One
end Corner.Directional
