module
public import Resonant.Directional.Paths
public import Resonant.Directional.Transport

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}


section
variable {A : Type} [TopologicalSpace A] {D : ι → Set A} {τ : A → ℝ}
  {v q : ι → ℝ → A → ℝ → X B} {a : ι → ℝ → A → ℝ → ℝ}
  {κ : ι × A → ℝ}

lemma Jets.project (h : Jets R D τ n v) : Jets R D τ n (fun i a x t => proj (v i a x t)) :=
  (h.clm (Z := X B →L[ℝ] ℝ) (pair B)).bilin (W := Operator B) h (ContinuousLinearMap.smulRightL ℝ (X B) (X B))

lemma Jets.shift (hp : Jets R D τ n q) (ha : Jets R D τ n a) (hv : Jets R D τ n v) :
    Jets R D τ n (fun i r x t => RankOne.shift (q i r x t) (a i r x t) (v i r x t)) := by
  have hc := hp.base.compact
  have h₁ := ((Jets.const hc τ n (1:X B)).sub hp).clm (Z := Operator B) (ContinuousLinearMap.mul ℝ (X B))
  have h₂ := hv.project.smul (ha.sub (Jets.const hc τ n (1:ℝ)))
  have ht := (Jets.const hc τ n (S B)).mul (A := Operator B) (h₁.add h₂)
  exact (Jets.const hc τ n (ContinuousLinearMap.id ℝ (X B))).sub ht

lemma Jets.green (hp : Jets R D τ n q) (ha : Jets R D τ n a) (hv : Jets R D τ n v)
    (hs : FamilyLine (across R D) (start (obs τ q)) (start (obs τ a)) (start (obs τ v)) κ) :
    Jets R D τ n (fun i r x t => RankOne.green (q i r x t) (a i r x t) (v i r x t)) := by
  have hc := hp.base.compact
  have hi := (hp.shift ha hv).inverse (hs.sep.mono fun _ h => h.invertible) hs.inverse_cost
  have hr := (Jets.const hc τ n (ContinuousLinearMap.id ℝ (X B))).sub hv.project
  exact hi.mul ((Jets.const hc τ n (S B)).mul hr)
end

def freqD (H : ℝ) (χ : RealChart N) (t : ℝ) := χ.b t / (timeH H t)^2

namespace Paths
variable (s : Paths B R L A₀ T p f)
include s

lemma freq (n : ℕ) : Tame R p n (fun i a => freqD (R.h i) ((f i).graph a)) := by
  unfold freqD
  simp only [div_eq_mul_inv]
  exact (s.eigen n).mul (inv_time R s.power n)

lemma line : FamilyLine (during R p)
    (fun z => potD B ((f z.1).data 0) ((f z.1).ref 0) (R.h z.1) z.2)
    (fun z => freqD (R.h z.1) ((f z.1).graph 0) z.2)
    (fun z => vecD B ((f z.1).graph 0) z.2)
    (fun z => radius (timeH (R.h z.1) z.2) (R.h z.1 ^ L)) := by
  refine ⟨over_iff.mpr ?_,(s.potential 0).base.val,(s.freq 0).base.val,
    radius_cost (R := during R p) (times_small R s.power) L⟩
  filter_upwards [s.slices] with i hi t ht
  have h := hi.self_of_nhds t ht
  exact h.line_at.line

lemma right (n : ℕ) :
    Tame R p n (fun i a => opD B ((f i).data a) ((f i).ref a) ((f i).graph a) (R.h i)) := by
  have hg := (s.potential n).green (s.freq n) (s.vector n) s.line
  exact hg.smul (inv_time R s.power n)

end Paths
end Corner.Directional
