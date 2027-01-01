module
public import Resonant.CircleAtlas.Criterion

@[expose] public noncomputable section
namespace Corner.PairAxes
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open CircleFrame
variable {z : E k} {u₁ u₂ : E m} {v₁ v₂ : E n}

structure Axes (k m n : ℕ) where
  split : E k ≃L[ℝ] E m × E n
  norm : ∀ x, ‖x‖^2 = ‖(split x).1‖^2 + ‖(split x).2‖^2

def standard (m n : ℕ) : Axes (m+n) m n where
  split := EuclideanSpace.finAddEquivProd
  norm x := by
    let L : E (m+n) ≃ₗᵢ[ℝ] WithLp 2 (E m × E n) :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
        (PiLp.sumPiLpEquivProdLpPiLp 2 _)
    exact (congrArg (· ^ 2) (L.norm_map x)).symm.trans (WithLp.prod_norm_sq_eq_of_L2 (L x))

namespace Axes
variable (A : Axes k m n)

def fst : E k →L[ℝ] E m := (ContinuousLinearMap.fst ℝ _ _).comp A.split.toContinuousLinearMap
def snd : E k →L[ℝ] E n := (ContinuousLinearMap.snd ℝ _ _).comp A.split.toContinuousLinearMap
def join (u : E m) (v : E n) := A.split.symm (u,v)

@[simp] lemma left (u : E m) (v : E n) : A.fst (A.join u v) = u :=
  congrArg Prod.fst (A.split.apply_symm_apply (u,v))

@[simp] lemma right (u : E m) (v : E n) : A.snd (A.join u v) = v :=
  congrArg Prod.snd (A.split.apply_symm_apply (u,v))

@[simp] lemma recover (x : E k) : A.join (A.fst x) (A.snd x) = x := A.split.symm_apply_apply x

lemma ext (hx : A.fst x = A.fst y) (hy : A.snd x = A.snd y) : x = y :=
  A.split.injective (Prod.ext hx hy)

lemma norm_sq (x : E k) : ‖x‖^2 = ‖A.fst x‖^2 + ‖A.snd x‖^2 := A.norm x

lemma norm_join (u : E m) (v : E n) : ‖A.join u v‖^2 = ‖u‖^2 + ‖v‖^2 := by
  rw [A.norm_sq,A.left,A.right]

lemma pairing (x y : E k) : ⟪x,y⟫ = ⟪A.fst x,A.fst y⟫ + ⟪A.snd x,A.snd y⟫ := by
  have h := A.norm_sq (x+y)
  rw [map_add,map_add,norm_add_sq_real,norm_add_sq_real,norm_add_sq_real] at h
  linarith [A.norm_sq x,A.norm_sq y]

lemma inner_join (u : E m) (v : E n) (x : E k) :
    ⟪A.join u v,x⟫ = ⟪u,A.fst x⟫ + ⟪v,A.snd x⟫ := by rw [A.pairing,A.left,A.right]

lemma bound₁ (x : E k) : ‖A.fst x‖ ≤ ‖x‖ := by
  nlinarith [A.norm_sq x,sq_nonneg ‖A.snd x‖,norm_nonneg x]

lemma bound₂ (x : E k) : ‖A.snd x‖ ≤ ‖x‖ := by
  nlinarith [A.norm_sq x,sq_nonneg ‖A.fst x‖,norm_nonneg x]

end Axes

end Corner.PairAxes
