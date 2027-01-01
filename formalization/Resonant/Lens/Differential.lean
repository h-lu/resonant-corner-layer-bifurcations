module
public import Resonant.Lens.Space

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}


namespace Cost
lemma dir (h : Cost b L A f) (e : E N) : Cost b L (A-L) (spaceD e f) := by
  have ht := Weighted.eval h (0,0,e)
  refine Weighted.restore (fun i => (b i).pow (A-L)) (ht.normed.congr ?_)
  intro i
  filter_upwards [h.near i] with z hz
  simp only [Pi.smul_apply,smul_eq_mul,diff_view _ _ _ hz.1 hz.2,Real.rpow_sub (b i).pos,
    inv_div]
  ring

lemma eulerD (h : Cost b L A f) : Cost b L A (euler f) := by
  refine (Weighted.eval h (1,0,0)).congr fun i => ?_
  filter_upwards [h.near i] with z hz
  exact (euler_view _ _ _ hz.1 hz.2).symm

lemma logarithm (h : Cost b L A f) (k : ℕ) : Cost b L A (logPiece k f) := by
  induction k generalizing f with
  | zero =>
    rw [show logPiece 0 f = f by funext a D; exact logs_zero _]
    exact h
  | succ k ih =>
    refine (ih h.eulerD).congr fun i => ?_
    filter_upwards [((h.smooth i).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)]
      with z hz
    have hh : ContDiffAt ℝ 1 (joint (f ((b i).c.run z.2.1) (b i).D)) (z.1,z.2.2) :=
      hz.comp (f := fun y : ℝ × E N => (y.1,z.2.1,y.2)) (z.1,z.2.2)
        (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))
    exact logs_succ hh k

lemma lap (h : Cost b L A f) : Cost b L (A-L-L) (lapPiece f) := by
  have ht (i : Fin N) := (h.dir (RefBuild.axis i)).dir (RefBuild.axis i)
  refine (sum (I := Finset.univ) (F := fun i => spaceD (RefBuild.axis i) (spaceD (RefBuild.axis i) f))
    (fun i _ => ht i)).congr fun i => ?_
  filter_upwards [((h.smooth i).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).eventually (by simp)]
    with z hz
  let p := f ((b i).c.run z.2.1) (b i).D z.1
  have hp : ContDiffAt ℝ 2 p z.2.2 := hz.comp (f := fun y => (z.1,z.2.1,y)) z.2.2
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  simp only [Probe.read,Finset.sum_apply]
  change Lap p z.2.2 = ∑ j : Fin N, df (df p (RefBuild.axis j)) (RefBuild.axis j) z.2.2
  rw [Lap,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin N) ℝ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_two_apply]
  unfold df
  have he := ((hp.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  symm
  exact (DFunLike.congr_fun (he.clm_apply (hasFDerivAt_const (RefBuild.axis j) z.2.2)).fderiv
    (RefBuild.axis j)).trans (by simp [RefBuild.axis])
end Cost

end Corner.Lens
