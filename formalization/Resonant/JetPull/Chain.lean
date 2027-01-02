module
public import Resonant.JetPull.Upgrade

@[expose] public noncomputable section
namespace Corner.JetPull
open Set Filter Topology Metric MeasureTheory TopologicalSpace Away Mixed Isolate
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 430000
variable {ι X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x y : X} {f : X → Y} {R : Regime ι} {a w : ι → X} {F : ι → X → Y} {G : ι → Y → Z}
  {n k : ℕ} {b : Bool} {M r h : ℝ}


lemma chain (hg : Path R (fun i => F i (a i)) b n G) (hf : Path R a false n F) :
    Path R a b n (fun i x => G i (F i x)) := by
  induction n generalizing Z with
  | zero => exact ⟨(hf.reg.and hg.reg).mono fun _ hi => hi.2.comp _ hi.1,hg.val⟩
  | succ n ih =>
    apply (ih hg.down hf.down).build
    intro v hv
    apply ((ih hg.differential hf.down).applyLeft (hf.next hv)).congr
    filter_upwards [hf.reg,hg.reg] with i hi hj
    filter_upwards [nearby hi,hi.continuousAt.eventually (nearby hj)] with x hx hy
    exact DFunLike.congr_fun ((hy.hasFDerivAt.comp x hx.hasFDerivAt).fderiv) _

lemma compact {S : Set X} (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ ∞ f x)
    (ha : ∀ᶠ i in R.l, a i ∈ S) (n : ℕ) : Path R a false n (fun _ => f) := by
  apply Run.of_iterated (ha.mono fun _ hi => hf _ hi)
  intro k _
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ k f) (fun x hx =>
    ((hf _ hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  exact Cost.of_le (Rate.const R (abs_nonneg C))
    (ha.mono fun _ hi => (hC _ hi).trans (le_abs_self _))

lemma identity (ha : Cost R false a) (n : ℕ) :
    Path R a false n (fun _ x => x) :=
  Run.linear (ContinuousLinearMap.id ℝ X) ha

variable {H : ι → ℝ × X → Y}

def times (H : ι → ℝ × X → Y) (j : ℕ) : ι → ℝ × X → Y :=
  fun i p => iteratedDeriv j (fun t => H i (t,p.2)) p.1

lemma times_path (h : Path R (fun i => ((0:ℝ),a i)) b (n+k) H) :
    Path R (fun i => ((0:ℝ),a i)) b n (times H k) := by
  induction k generalizing H with
  | zero =>
    have he : times H 0 = H := by funext i p; rw [times,iteratedDeriv_zero]
    rw [he]
    exact h
  | succ k ih =>
    apply (ih (h.next (Cost.const R ((1:ℝ),(0:X))))).congr
    filter_upwards [h.reg] with i hi
    filter_upwards [eventually_eventually_nhds.mpr (nearby hi)] with p hp
    rw [times,iteratedDeriv_succ',times]
    apply Filter.EventuallyEq.iteratedDeriv_eq
    have hc : ContinuousAt (fun t => (t,p.2)) p.1 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hc.eventually hp] with t ht
    have he := ht.hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) p.2 t))
    exact DFunLike.congr_fun he.fderiv (1:ℝ)

lemma time_cost (h : Path R (fun i => ((0:ℝ),a i)) b (n+k) H) :
    Cost R b (fun i => iteratedFDeriv ℝ n
      (fun x => iteratedDeriv k (fun t => H i (t,x)) 0) (a i)) :=
  (Run.pre (σ := a) (ContinuousLinearMap.inr ℝ ℝ X)
    (times_path (n := n) (k := k) h)).iterated n le_rfl

end Corner.JetPull
