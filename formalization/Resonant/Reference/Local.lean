module
public import Resonant.Reference.Scale

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}

lemma Size.restrict (hf : Size O a f) (hs : K ⊆ O) : Size K a f := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,hf.mono fun _ hh _ hx => hh _ (hs hx)⟩

lemma Size.join (hf : Size O a f) (hg : Size S a f) : Size (O ∪ S) a f := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
  filter_upwards [hf,hg,small] with h hf hg hh x hx
  rcases hx with hx|hx
  · exact (hf _ hx).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Real.rpow_nonneg hh.1.le _))
  exact (hg _ hx).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (Real.rpow_nonneg hh.1.le _))

lemma Stage.restrict (hf : Stage O L k a f) (hs : K ⊆ O) : Stage K L k a f := by
  induction k generalizing f a with
  | zero => exact ⟨hf.1.mono fun _ hh _ hx => hh _ (hs hx),hf.2.restrict hs⟩
  | succ k ih => exact ⟨ih hf.1,fun o => ih (hf.2 o)⟩

lemma Stage.join (hf : Stage O L k a f) (hg : Stage S L k a f) :
    Stage (O ∪ S) L k a f := by
  induction k generalizing f a with
  | zero =>
    refine ⟨?_,hf.2.join hg.2⟩
    filter_upwards [hf.1,hg.1] with h hf hg x hx
    exact hx.elim (hf x) (hg x)
  | succ k ih => exact ⟨ih hf.1 hg.1,fun o => ih (hf.2 o) (hg.2 o)⟩

lemma Est.restrict (hf : Est O L a f) (hs : K ⊆ O) : Est K L a f :=
  fun k => (hf k).restrict hs

lemma Est.join (hf : Est O L a f) (hg : Est S L a f) : Est (O ∪ S) L a f :=
  fun k => (hf k).join (hg k)

lemma Est.lap (hf : Est K L a f) : Est K L (a-L-L) (fun h => Lap (f h)) := by
  have hu (i : Fin N) : Est K L (a-L-L) (actD (some i) (actD (some i) f)) :=
    (hf.act (some i)).act (some i)
  apply (Est.series (I := Finset.univ) (fun i _ => hu i)).congr
  filter_upwards [hf.smooth] with h hh x hx
  filter_upwards [((hh _ hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)] with ⟨t,y⟩ hy
  have ht : ContDiffAt ℝ 2 (f t) y :=
    hy.comp (f := fun z => (t,z)) y (contDiffAt_const.prodMk contDiffAt_id)
  symm
  change Lap (f t) y = ∑ i : Fin N, df (df (f t) (axis i)) (axis i) y
  rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  unfold df
  have he := ((ht.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  symm
  exact (DFunLike.congr_fun (he.clm_apply (hasFDerivAt_const (axis i) y)).fderiv
    (axis i)).trans (by simp [axis])

end Corner.RefBuild
