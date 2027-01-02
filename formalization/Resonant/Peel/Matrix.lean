module
public import Resonant.Peel.Metric

@[expose] public noncomputable section
namespace Corner.Peel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Strip Band Shear Asymptotics
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G : Strip.Field} {f g a : Line} {v : Normal} {M : Cylinder} {S : Meridian.Scale}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {u w e d : Point → ℝ}
  {I J : Axis} {p : Plane} {q : Point} {A : ℕ → Strip.Field} {l : ℤ}
  {d₁ : Data 2} {D : Set (Corner.E 2)} {U : Family 2}
open Envelope
variable {Y : Coeff 2}


def divided (S : Meridian.Scale) (M : Cylinder) (i j : Axis) (h : ℝ) (p : Strip.Plane) :=
  Shear.normalized S M i j h p / h

def trunc (A : ℕ → Strip.Field) (n : ℕ) (h : ℝ) (p : Strip.Plane) :=
  ∑ i ∈ Finset.range n, h^i * A i p

structure Entry (S : Meridian.Scale) (M : Cylinder) (I J : Axis) (A : ℕ → Strip.Field) : Prop where
  reg : ∀ n, Symbol (A n)
  first : A 0 = fun p => Shear.leading M p I J
  rem : ∀ n, Shear.Error n (fun h p => divided S M I J h p - switch M h p.1 * trunc A n h p)

lemma entry (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) (hs : S.L.potential = v.lower) (i j : Axis) :
    ∃ A, Entry S M i j A := by
  have ht : Jet (fun q => Band.change v M q i j) :=
    (raw hv hd hD hm i j).congr (Eventually.of_forall fun q =>
      (FormSpeed.raw_eq (Strip.frame hm.1) hm.2.1 v i j q).symm)
  obtain ⟨w,A,hA,h₁,h₂⟩ := ht.leading (F := fun p => Shear.leading M p i j)
    (Shear.matrix_lin hv hd hD hm i j)
  refine ⟨A,hA.reg,h₁,fun n => Shear.local_error ?_ ?_⟩
  · obtain ⟨e,he,h₃⟩ := hA.rem n
    have hc := Shear.Poly.bdd (Band.cutoff (Strip.frame hm.1))
    refine ⟨_,hc.mul he,?_⟩
    filter_upwards [Band.pos,h₂,h₃] with q hp hq heq
    rw [divided,Shear.restore hs M q i j hp,hq,heq,sub_eq_iff_eq_add,div_eq_iff hp.ne']
    unfold sample trunc
    ring
  filter_upwards [Strip.valid hm.1] with h ha p hp
  rw [divided,Shear.outside ha S hp i j,ha.off (le_of_not_ge hp),zero_div,zero_mul,sub_zero]

abbrev Entries := Axis → Axis → ℕ → Strip.Field

def Table (S : Meridian.Scale) (M : Cylinder) (Z : Entries) :=
  ∀ i j, Entry S M i j (Z i j)

theorem table (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D)
    (hm : PlaneModel v d₁ D M) (hs : S.L.potential = v.lower) :
    ∃ Z, Table S M Z := by
  choose Z hZ using entry hv hd hD hm hs
  exact ⟨Z,hZ⟩


end Corner.Peel
