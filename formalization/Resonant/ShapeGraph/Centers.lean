module
public import Resonant.ShapeGraph.Laws

@[expose] public noncomputable section
namespace Corner.ShapeGraph
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : ℝ → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers
variable {K : Set ℝ} {H : Line} {U : ℝ → Levels} {Y : ℝ → Cylinder}
  {W : ℝ → Traveling} {P : Revolution} {σ τ : Bool} {l k d q : ℕ} {z u w : ℝ}
variable {J D : Set ℝ}


abbrev mean (U : ℝ → Levels) (n m : ℕ) := fun x h => meanLevel (U x) h n m

def Graphs (A : ℝ) (K : Set ℝ) (U : ℝ → Levels) :=
  ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ δ > (0:ℝ), ∃ j : ℕ, ∀ n m, j ≤ n+m →
    (∀ σ, ∃ H, Graph A K ε C δ n m (copy U n m σ) H) ∧
    ∃ H, Graph A K ε C δ n m (mean U n m) H

lemma Uniform.graphs (R : Uniform v (Icc a b) Y U r C ε) (ha : 0 < a) (hb : a ≤ b) :
    Graphs v.a (Icc a b) U := by
  have hp := ha.trans_le hb
  have hA := R.size.amplitude
  have hC := R.size.cost
  refine ⟨ε,R.size.endpt,constant v.a a b C,by unfold constant; positivity,fun δ hδ => ?_⟩
  obtain ⟨η,hη,he,hr,j,hj⟩ := R.brackets ha hδ
  refine ⟨j,fun n m h => ⟨fun σ => graph R.size (R.info n m σ) (hj n m h σ) ha hη he hr,?_⟩⟩
  exact graph R.size ((R.info n m false).mid (R.info n m true))
    ((hj n m h false).mid (hj n m h true)) ha hη he hr

/-- Smoothness is needed only for the sum of a pair at its high mean zero. -/
def HighTrace (K : Set ℝ) (U : ℝ → Levels) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ n m, High h n → meanLevel (U x) h n m = 0 →
    ContDiffAt ℝ ∞ (Function.uncurry (mean U n m)) (x,h)

lemma small_root (hA : 0 < A) (ha : 0 < a) (ht : 0 < t) (hδ : 0 < δ) :
    ∃ j : ℕ, ∀ n m, j ≤ n+m → ∀ (F : ℝ → Line) H,
      Graph A (Icc a b) ε C δ n m F H → ∀ x ∈ Icc a b, H x ∈ Ioo 0 t := by
  obtain ⟨j,hj⟩ := ref_uniform (b := b) hA ha (show 0 < t/(δ+1) by positivity)
  refine ⟨j,fun n m h F H hg x hx => ?_⟩
  obtain ⟨hh,_,he,_⟩ := hg.2.1 x hx
  have hd := hj n m h x hx
  have hr : H x / reference A x n m ≤ δ + 1 := by
    rw [reference,div_div_eq_mul_div]
    exact sub_le_iff_le_add.mp (abs_le.mp he).2
  exact ⟨hh.1,((div_le_iff₀ hd.1).mp hr).trans_lt
    ((lt_div_iff₀' (by positivity : 0 < δ+1)).mp hd.2)⟩

lemma Graphs.centers (hg : Graphs v.a (Icc a b) U) (ha : 0 < a) (hA : 0 < v.a)
    (hs : HighTrace (Icc a b) U) : ShapeCenters v (Icc a b) U := by
  obtain ⟨ε,hε,C,hC,hc⟩ := hg
  obtain ⟨t,ht,ht'⟩ := (nhdsGT_basis 0).mem_iff.mp hs
  refine ⟨ε,hε,C,hC,fun δ hδ => ?_⟩
  obtain ⟨j,hj⟩ := hc δ hδ
  obtain ⟨k,hk⟩ := small_root (b := b) (ε := ε) (C := C) hA ha ht hδ
  refine ⟨max j k,fun n m h => ?_⟩
  obtain ⟨hu,H,hH⟩ := hj n m ((le_max_left ..).trans h)
  refine ⟨hu,fun _ => ⟨H,hH,fun x hx hh => ?_⟩⟩
  exact ht' (hk n m ((le_max_right ..).trans h) _ H hH x hx) x hx n m hh (hH.2.1 x hx).2.1


end Corner.ShapeGraph
