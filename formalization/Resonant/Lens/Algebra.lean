module
public import Resonant.Lens.Base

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


def fixedField (p : Slow N ℝ) : Piece N := fun a _ _ => p a
def realPower (A : ℝ) : Piece N := fun _ _ h _ => h^A
def coeff (r : ℝ) : Piece N := fun _ _ _ _ => r
def fixedPow (k : ℕ) : Piece N := fun _ _ h _ => h^k

namespace Same
lemma symm (he : Same b f g) : Same b g f := fun i => (he i).symm
lemma add (he : Same b f g) (he' : Same b u w) : Same b (f+u) (g+w) :=
  fun i => (he i).add (he' i)
lemma sub (he : Same b f g) (he' : Same b u w) : Same b (f-u) (g-w) :=
  fun i => (he i).sub (he' i)
lemma mul (he : Same b f g) (he' : Same b u w) : Same b (f*u) (g*w) :=
  fun i => (he i).mul (he' i)
lemma refl (b : ι → Probe M) (f : Piece N) : Same b f f := fun _ => .rfl
lemma positive (h : ∀ (p : Probe M) (z : Box N), 0 < z.1 → p.read f z = p.read g z) :
    Same b f g := fun i => ((continuousAt_fst : ContinuousAt Prod.fst (b i).loc).eventually
      (Ioi_mem_nhds (b i).pos)).mono fun _ hz => h _ _ hz
end Same

namespace Cost
lemma reindex (h : Cost b L A f) (σ : κ → ι) : Cost (b ∘ σ) L A f :=
  Weighted.reindex h σ

lemma smooth (h : Cost b L A f) (i : ι) :
    ContDiffAt ℝ ∞ ((b i).read f) (b i).loc :=
  (b i).unscale (L := L) (Weighted.smooth h i)

lemma value (h : Cost b L A f) : ∃ C > 0, ∀ i,
    |f (b i).a (b i).D (b i).h (b i).x| ≤ C*(b i).h^A := by
  simpa only [Probe.view_zero,Real.norm_eq_abs] using Weighted.value h

lemma congr (h : Cost b L A f) (he : Same b g f) : Cost b L A g :=
  Weighted.congr h (he.scaled L)

lemma lower (h : Cost b L A f) (hl : B ≤ A) : Cost b L B f :=
  Weighted.mono h (fun i => (b i).anti hl)

lemma add (h : Cost b L A f) (h' : Cost b L A g) : Cost b L A (f+g) := Weighted.plus h h'

lemma mul (h : Cost b L A f) (h' : Cost b L B g) : Cost b L (A+B) (f*g) :=
  (Weighted.mul h h').change fun i => (Real.rpow_add (b i).pos A B).symm

lemma scalar (h : Cost b L A f) (r : ℝ) : Cost b L A (coeff r*f) :=
  Weighted.scalar h r

lemma neg (h : Cost b L A f) : Cost b L A (-f) := by
  have he : -f = coeff (-1)*f := by ext; simp [coeff]
  rw [he]
  exact h.scalar _

lemma sub (h : Cost b L A f) (h' : Cost b L A g) : Cost b L A (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

lemma sum {I : Finset κ} {F : κ → Piece N} (h : ∀ j ∈ I, Cost b L A (F j)) :
    Cost b L A (∑ j ∈ I, F j) := by
  refine Weighted.congr (Weighted.sum (B := fun j i => (b i).view L (F j))
    (fun i => (b i).pow A) h) ?_
  exact fun _ => .of_forall fun _ => by simp [Probe.view,Probe.read,Finset.sum_apply]

lemma tame (h : Cost b L 0 f) :
    Tame (fun _ : ι => (0:Box N)) (fun i => (b i).view L f) := by
  simpa only [Real.rpow_zero,inv_one,one_smul] using Weighted.normed h

lemma plain (h : Tame (fun _ : ι => (0:Box N)) (fun i => (b i).view L f)) : Cost b L 0 f :=
  (Weighted.unit h).change fun _ => (Real.rpow_zero _).symm

lemma const (r : ℝ) (b : ι → Probe M) (L : ℝ) : Cost b L 0 (coeff r) :=
  plain (Tame.const _ _)

lemma zero (b : ι → Probe M) (L A : ℝ) : Cost b L A 0 := by
  exact Weighted.restore (fun i => (b i).pow A) (by
    change Tame _ (fun i => ((b i).h^A)⁻¹ • (0:Box N → ℝ))
    simp only [smul_zero]
    exact Tame.const _ _)

lemma split {P Q : ι → Prop} (hc : ∀ i, P i ∨ Q i)
    (hp : Cost (b ∘ (Subtype.val : Subtype P → ι)) L A f)
    (hq : Cost (b ∘ (Subtype.val : Subtype Q → ι)) L A f) : Cost b L A f := by
  refine ⟨fun i => (b i).pow _,fun i => ?_,fun k => ?_⟩
  · exact (hc i).elim (fun h => Weighted.smooth hp ⟨i,h⟩) (fun h => Weighted.smooth hq ⟨i,h⟩)
  obtain ⟨C,hC,hh⟩ := Weighted.bound hp k
  obtain ⟨D,hD,hd⟩ := Weighted.bound hq k
  refine ⟨max C D,by positivity,fun i => ?_⟩
  rcases hc i with hi|hi
  · exact (hh ⟨i,hi⟩).trans (mul_le_mul_of_nonneg_right (le_max_left ..) ((b i).pow _).le)
  exact (hd ⟨i,hi⟩).trans (mul_le_mul_of_nonneg_right (le_max_right ..) ((b i).pow _).le)

end Cost

end Corner.Lens
