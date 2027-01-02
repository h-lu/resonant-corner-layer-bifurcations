module
public import Resonant.PairAxes.Split
public import Corner.Tori

@[expose] public noncomputable section
namespace Corner.Rotation
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}

def parts {n k m : ℕ} (hn : n = k+m) : Axes n k m := hn.symm ▸ standard k m

lemma coord_eq (u : E n) (i : Fin n) : coord u i.val = u i := by
  simp [coord,Fin.val_inj]

lemma first (hn : n = k+m) (u : E n) (i : Fin k) :
    (parts hn).fst u i = coord u i.val := by
  subst n
  exact (coord_eq u (i.castAdd m)).symm

lemma second (hn : n = k+m) (u : E n) (i : Fin m) :
    (parts hn).snd u i = coord u (k+i.val) := by
  subst n
  exact (coord_eq u (i.natAdd k)).symm

def big (k j : ℕ) : Axes (k+1+j) k (j+1) :=
  parts (by omega)

def small (k : ℕ) : Axes (k+1) k 1 := parts rfl

lemma last (a : E (k+1)) : tau a = (small k).snd a 0 := by
  rw [small,second,tau]; simp

lemma last_coord (a : E (k+1)) : tau a = a (Fin.last k) := by
  simpa [tau] using coord_eq a (Fin.last k)

lemma radius (x : E (k+1+j)) :
    Real.sqrt (∑ l : Fin (j+1), (coord x (k+l.val))^2) = ‖(big k j).snd x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [big,second,Real.norm_eq_abs,sq_abs]

@[simp] lemma front (x : E (k+1+j)) :
    (small k).fst (quotient (k+1) j x) = (big k j).fst x := by
  ext i
  rw [small,big,first,first,← show (i.castAdd 1).val = i.val from rfl,coord_eq]
  simp [quotient,ne_of_lt i.isLt]

@[simp] lemma height (x : E (k+1+j)) :
    tau (quotient (k+1) j x) = ‖(big k j).snd x‖ := by
  rw [last_coord,← radius]
  simp [quotient]

end Corner.Rotation
