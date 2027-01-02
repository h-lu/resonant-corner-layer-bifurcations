module
public import Resonant.Directional.One
public import Resonant.Isolate.Gain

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


namespace One
variable {G : Y → Z} {y : Y}

lemma transform (h : One R D f) (hg : ∀ᶠ z in (across R D).l, ContDiffAt ℝ 1 G (start f z))
    (hv : Cost (across R D) false (fun z => G (start f z)))
    (hr : Cost (across R D) false (rate (fun i a x => G (f i a x)))) :
    One R D (fun i a x => G (f i a x)) := by
  refine mk' h.compact ?_ ?_ hv hr
  · filter_upwards [h.cont,over_iff.mp hg] with i hc hi x hx
    have h₀ : ContinuousAt G (f i 0 x) := (hi _ hx).continuousAt
    exact h₀.comp_continuousWithinAt (hc x hx)
  · filter_upwards [h.compact,h.cont,h.bounded,over_iff.mp hg] with i hs hc hb hi
    obtain ⟨c,v,hd,he⟩ := hb
    exact ⟨_,compose hs hd hc he (G := G) hi⟩

lemma map (h : One R D f) (hg : ContDiffAt ℝ ω G y)
    (ht : Tendsto (start f) (across R D).l (𝓝 y)) :
    One R D (fun i a x => G (f i a x)) := by
  have he := ht.eventually (hg.eventually (by simp))
  refine h.transform (he.mono fun _ hi => hi.of_le (by simp))
    (Germ.poly (hg.continuousAt.tendsto.comp ht)) ?_
  have hc := Germ.poly ((hg.continuousAt_fderiv (by simp)).tendsto.comp ht)
  apply (Isolate.apply_right hc h.var).congr
  filter_upwards [he,h.diff] with z hz hd
  exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hd).deriv

lemma clm (h : One R D f) (L : Y →L[ℝ] Z) :
    One R D (fun i a x => L (f i a x)) := by
  refine h.transform (G := L) (Eventually.of_forall fun _ => L.contDiff.contDiffAt)
    (h.val.clm L) ((h.var.clm L).congr ?_)
  exact h.diff.mono fun _ hi => (L.hasFDerivAt.comp_hasDerivAt 0 hi).deriv

lemma add (h : One R D f) (h' : One R D g) :
    One R D (fun i a x => f i a x + g i a x) :=
  (h.prod h').clm (ContinuousLinearMap.fst ℝ Y Y + ContinuousLinearMap.snd ℝ Y Y)

lemma sub (h : One R D f) (h' : One R D g) :
    One R D (fun i a x => f i a x - g i a x) :=
  (h.prod h').clm (ContinuousLinearMap.fst ℝ Y Y - ContinuousLinearMap.snd ℝ Y Y)

lemma app {A : ι → ℝ → X → Y →L[ℝ] Z} (h : One R D A) (hf : One R D f) :
    One R D (fun i a x => A i a x (f i a x)) := by
  refine (h.prod hf).transform (G := fun z => z.1 z.2)
    (Eventually.of_forall fun _ => contDiffAt_fst.clm_apply contDiffAt_snd)
    (Isolate.apply_right h.val hf.val) ?_
  have hc := (Isolate.apply_right h.var hf.val).add (Isolate.apply_right h.val hf.var)
  apply hc.congr
  filter_upwards [h.diff,hf.diff] with z hz hd
  exact (hz.clm_apply hd).deriv

lemma static (hs : ∀ᶠ i in R.l, IsCompact (D i)) {v : ι → X → Y}
    (hc : ∀ᶠ i in R.l, ContinuousOn (v i) (D i))
    (hv : Cost (across R D) false (Function.uncurry v)) :
    One R D (fun i _ => v i) := by
  refine mk' hs hc (Eventually.of_forall fun i => ⟨fun _ => 0,?_⟩) hv ?_
  · apply of_remainder
    intro ε hε
    exact Eventually.of_forall fun a _ _ => by simp only [sub_self,smul_zero,norm_zero]; positivity
  · exact (Cost.zero (Y := Y) _ _).congr (Eventually.of_forall fun z => (hasDerivAt_const (0:ℝ) (v z.1 z.2)).deriv)

lemma congr (h : One R D f) (he : ∀ᶠ i in R.l, ∀ᶠ a in 𝓝 (0:ℝ), EqOn (g i a) (f i a) (D i)) :
    One R D g := by
  refine mk' h.compact ?_ ?_ (h.val.congr (over_iff.mpr ?_)) (h.var.congr (over_iff.mpr ?_))
  · exact (h.cont.and he).mono fun _ hi => hi.1.congr hi.2.self_of_nhds
  · filter_upwards [he,h.first] with i hi hf
    refine ⟨vel f i,of_remainder fun ε hε => ?_⟩
    filter_upwards [hi,hf.2 ε hε] with a ha hb x hx
    rw [ha hx,hi.self_of_nhds hx]
    exact hb x hx
  · exact he.mono fun _ hi _ hx => hi.self_of_nhds hx
  · filter_upwards [he] with i hi x hx
    exact EventuallyEq.deriv_eq (hi.mono fun _ h => h hx)

end One
end Corner.Directional
