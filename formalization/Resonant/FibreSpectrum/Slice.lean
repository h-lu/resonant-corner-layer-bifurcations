module
public import Resonant.FibreAction.Fixed
public import Resonant.StaticFrames.Regular

@[expose] public noncomputable section
namespace Corner.FibreSpectrum
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction
variable {D : Symmetries B} {A : Spectrum β U h} {i : ℕ}

def Eigen (β : Weight B) (h : ℝ) (u : X B) (a : ℝ) (v : X B) :=
  Acts h u v (β.density*(a • v))

lemma Eigen.smul (he : Eigen β h u a v) (s : ℝ) : Eigen β h u a (s • v) := by
  unfold Eigen at *
  rw [smul_comm a s,mul_smul_comm]
  exact he.smul _

lemma Eigen.sub (he : Eigen β h u a v) (hf : Eigen β h u a w) : Eigen β h u a (v-w) := by
  unfold Eigen at *
  rw [smul_sub,mul_sub]
  exact he.sub hf

lemma Eigen.sum {α : Type} {w : α → X B} {F : Finset α}
    (he : ∀ i ∈ F, Eigen β h u a (w i)) : Eigen β h u a (∑ i ∈ F, w i) := by
  unfold Eigen at *
  rw [Finset.smul_sum,Finset.mul_sum]
  exact Acts.sum he

lemma Eigen.orthogonal (he : Eigen β h u a v) (hf : Eigen β h u b w)
    (hh : 0 < h) (hne : a ≠ b) : β.mass v w = 0 := by
  have hv := Acts.symm he hf hh
  rw [← β.mass_left,mass_right,map_smul,smul_apply,smul_eq_mul,map_smul,smul_eq_mul] at hv
  exact (mul_eq_mul_right_iff.mp hv).resolve_left hne

lemma Eigen.coeff (he : Eigen β h A.base a v) (hi : A.val i ≠ a) : A.coeff i v = 0 := by
  have hh := A.weighted he i
  rw [map_smul,smul_eq_mul] at hh
  exact (mul_eq_mul_right_iff.mp hh).resolve_left hi.symm

def same (A : Spectrum β U h) (a : ℝ) : Finset ℕ :=
  (A.finite (I := {a}) (bddAbove_singleton)).toFinset

@[simp] lemma mem_same : i ∈ same A a ↔ A.val i = a := by simp [same]

def projection (A : Spectrum β U h) (a : ℝ) (u : X B) :=
  ∑ i ∈ same A a, A.coeff i u • A.vec i

lemma eigen (A : Spectrum β U h) (a : ℝ) (v : X B) :
    Eigen β h A.base a (projection A a v) := by
  apply Eigen.sum
  intro i hi
  rw [← mem_same.mp hi]
  exact Eigen.smul (A.eigen (A.mode i) (A.field_eq i)) _

lemma coord (A : Spectrum β U h) (a : ℝ) (v : X B) (i : ℕ) :
    A.coeff i (projection A a v) = if A.val i = a then A.coeff i v else 0 := by
  simp [projection,map_sum,A.ortho]

lemma detects (A : Spectrum β U h) (u : X B) (hv : Eigen β h A.base a v) :
    β.mass (projection A a u) v = β.mass u v := by
  refine HasSum.unique (A.parseval _ _) ?_
  apply (A.parseval u v).congr
  intro I
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [coord]
  split
  · rfl
  · simp [hv.coeff (by assumption : A.val i ≠ a)]

lemma Eigen.motion (he : Eigen β h u a v) (hb : β.vec ∈ D.fixed) (hu : u ∈ D.fixed)
    {G : Motion B} (hg : G ∈ D.moves) : Eigen β h u a (G.pull v) := by
  have hh := G.acts (D.mean_eq G hg) (hu G hg) he
  rw [G.mul,D.den hb G hg,map_smul] at hh
  exact hh

lemma fixed (hb : β.vec ∈ D.fixed) (hu : A.base ∈ D.fixed) (hv : v ∈ D.fixed) (a : ℝ) :
    projection A a v ∈ D.fixed := by
  intro G hg
  let w := projection A a v
  have hw := eigen A a v
  have hq := hw.motion hb hu hg
  have hm := G.weighted (D.inv hb G hg)
  have he : β.mass w (G.pull w) = β.mass w w := by
    rw [show β.mass w (G.pull w) = _ from detects A v hq,
      show β.mass w w = _ from detects A v hw,← hm v w,hv G hg]
  by_contra hn
  have hp : 0 < β.mass (G.pull w - w) (G.pull w - w) := β.mass_pos (sub_ne_zero.mpr hn)
  simp only [map_sub,sub_apply,hm,β.comm (G.pull w) w,he] at hp
  linarith

end Corner.FibreSpectrum
