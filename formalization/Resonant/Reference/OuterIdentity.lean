module
public import Resonant.Reference.OuterSeries
public import Resonant.Reference.Inside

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

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}

/-- The sum before its last boundary correction. -/
def partialOuter (p ρ : Field N) (W : Coeff N) (l : ℕ) (ε : ℝ) (x : E N) :=
  p x + ε * innerSum ρ W l ε x

def rightSeq (ρ δ p : Field N) (W : Coeff N) (x : E N) (s : ℝ) (i : ℕ) :=
  forcing ρ δ p W i x s

def driftSeq (ρ δ p : Field N) (W : Coeff N) (x : E N) (s : ℝ) :=
  middleSeq ρ W x s + (fun i => δ x * s * verticalSeq W x s i) + initial (Lap p x)

lemma right_eq (ρ δ p : Field N) (W : Coeff N) (x : E N) (s : ℝ) :
    rightSeq ρ δ p W x s = driftSeq ρ δ p W x s - conv (value W x s) +
      delay (horizontalSeq W x s) := by
  ext i
  simp only [rightSeq,driftSeq,forcing,drift,quadratic,value,conv,delay,initial,
    middleSeq,verticalSeq,horizontalSeq,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Finset.sum_apply,
    coeff,time]
  split_ifs <;> simp [coeff] <;> ring

lemma Outer.identity (hw : Outer K γ ρ δ p q W) (hx : x ∈ K) (s : ℝ) :
    (fun i => (γ x)^2 * (value W x s - verticalSeq W x s) i) =
      delay (rightSeq ρ δ p W x s) := by
  ext i
  change principal γ (W i) x s = _
  cases i with
  | zero => rw [hw.kernel]; simp [delay]
  | succ i =>
    simp only [delay,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    exact congrFun ((hw.step i x hx).eq_of_nhds) s

lemma boundary_algebra {w u v b c : ℕ → ℝ} {g : ℝ}
    (he : (fun i => g * (w-v) i) = delay u)
    (hu : u = b - conv w + delay c) (l : ℕ) (ε : ℝ) :
    g * (trunc l ε w - trunc l ε v) - ε * trunc l ε b - ε^2 * trunc l ε c +
      ε * (trunc l ε w)^2 =
      ε^(l+1) * (ε * top l ε w - u l - ε * c l) := by
  have hi := congrArg (trunc l ε) he
  rw [trunc_scale,trunc_sub,eq_sub_iff_add_eq.mpr (trunc_delay l ε u).symm] at hi
  have hh : trunc l ε u = trunc l ε b - trunc l ε (conv w) + trunc l ε (delay c) := by
    rw [hu,trunc_add,trunc_sub]
  rw [hi,hh,trunc_sq]
  linear_combination -ε * trunc_delay l ε c

def outerLeft (ρ δ p : Field N) (W : Coeff N) (l : ℕ) (ε : ℝ) (x : E N) :=
  let s := ρ x/ε
  ε * top l ε (value W x s) - rightSeq ρ δ p W x s l - ε * horizontalSeq W x s l

lemma partial_lap (ho : IsOpen O) (hp : Smooth O p) (hr : Smooth O ρ)
    (hw : ∀ i, Reg O (W i)) (hx : x ∈ O) (l : ℕ) (ε : ℝ) :
    Lap (partialOuter p ρ W l ε) x =
      Lap p x + ε * (trunc l ε (horizontalSeq W x (ρ x/ε)) +
      ε⁻¹ * trunc l ε (middleSeq ρ W x (ρ x/ε)) +
      ((ε⁻¹)^2 * speedSq ρ x) * trunc l ε (verticalSeq W x (ρ x/ε))) := by
  rw [← sum_lap ho hr hw hx]
  have hs := (sum_smooth hr hw l ε x hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  exact (((hp x hx).of_le (by simp : (2:ℕ∞ω) ≤ ∞)).laplacian_add
    (contDiffAt_const.mul hs)).trans (congrArg (Lap p x + ·)
      (InnerProductSpace.laplacian_smul ε hs))

lemma Outer.residual (hw : Outer K γ ρ δ d.m q W) (ho : IsOpen O) (hs : O ⊆ K)
    (hm : Smooth O d.m) (hr : Smooth O ρ) (hx : x ∈ O) (hg : (γ x)^2 = 2 * |d.q x|)
    (hh : speedSq ρ x = (γ x)^2 + δ x * ρ x) (l : ℕ) {ε : ℝ} (ht : 0 < ε)
    (he : h^3 = ε^2) :
    F d h (partialOuter d.m ρ W l ε) x = ε^(l+2) * outerLeft ρ δ d.m W l ε x := by
  have hp : ∀ i, Reg O (W i) := fun i _ hy => (hw.packet i).reg _ (hs hy)
  have hf := boundary_algebra (hw.identity (hs hx) (ρ x/ε)) (right_eq ..) l ε
  rw [driftSeq,trunc_add,trunc_add,trunc_scale,trunc_initial] at hf
  rw [F,partial_lap ho hm hr hp hx,partialOuter,innerSum,he,hh,pow_succ ε (l+1),outerLeft]
  have hv : (d.m x + ε * trunc l ε (value W x (ρ x/ε)) - d.p x) =
      |d.q x| + ε * trunc l ε (value W x (ρ x/ε)) := by unfold Data.m; ring
  rw [hv,← sq_abs (d.q x),hg]
  rw [hg] at hf
  rw [mul_comm (ε^(l+1)),mul_assoc ε (ε^(l+1)),← hf]
  field_simp
  ring

end Corner.RefBuild
