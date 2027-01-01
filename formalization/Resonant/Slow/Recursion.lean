module
public import Resonant.Slow.Input

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}

def SeriesBound (T : Collar d) (K : Set (E N)) (B : Coeff N) :=
  ∀ n, Rapid (region T) K (B n)

def drag (W Y : Coeff N) (n : ℕ) :=
  ∑ i ∈ Finset.range n, W (n-i)*Y i

def sourceAt (T : Collar d) (W B Y : Coeff N) (n : ℕ) :=
  B n + (if n = 0 then 0 else mixed T.ρ (Y (n-1))) +
    (if n ≤ 1 then 0 else slow (Y (n-2))) - drag W Y n - drag W Y n

lemma source_eq (T : Collar d) (W B : Coeff N)
    (he : ∀ i < n, Y i = Z₁ i) : sourceAt T W B Y n = sourceAt T W B Z₁ n := by
  have h₁ : drag W Y n = drag W Z₁ n :=
    Finset.sum_congr rfl fun i hi => by rw [he _ (Finset.mem_range.mp hi)]
  unfold sourceAt
  rw [h₁]
  split_ifs
  · rfl
  · omega
  · rw [he (n-1) (by omega)]
  · rw [he (n-1) (by omega),he (n-2) (by omega)]

lemma source_rapid (q : Patch d D T K) (hw : RefBuild.Tube v d D T W)
    (hb : SeriesBound T K B) (hy : ∀ i < n, Rapid (region T) K (Y i)) :
    Rapid (region T) K (sourceAt T W B Y n) := by
  have ho := region_open T
  have hk := q.compact.isClosed
  have h₀ : Rapid (region T) K (drag W Y n) :=
    Rapid.sum ho fun i hi => (hy i (Finset.mem_range.mp hi)).mul (Inner.bound hw (n-i)) ho
  refine ((((hb n).add ?_ ho).add ?_ ho).sub h₀ ho).sub h₀ ho
  · split
    · exact Rapid.zero ..
    exact (hy _ (by omega)).mixed ho hk (coord_smooth T)
  split
  · exact Rapid.zero ..
  exact (hy _ (by omega)).slow ho hk

structure Formal (T : Collar d) (K : Set (E N)) (W B Y : Coeff N) : Prop where
  rapid : SeriesBound T K Y
  eqn : ∀ n, ∀ x ∈ region T, act (W 0) (Y n) x = sourceAt T W B Y n x
  unique : ∀ x ∈ region T, ∀ w, ShiftedSolve (W 0 x) (B 0 x) w 0 → w = Y 0 x

theorem formal (hv : Calibrated v) (q : Patch d D T K)
    (hw : RefBuild.Tube v d D T W) (hb : SeriesBound T K B) :
    ∃ Y, Formal T K W B Y := by
  let Q : ℕ → Coeff N → (E N → Line) → Prop := fun n Y Z =>
    ∀ x ∈ region T, act (W 0) Z x = sourceAt T W B Y n x ∧
      ∀ w, ShiftedSolve (W 0 x) (sourceAt T W B Y n x) w 0 → w = Z x
  have hd : ∀ n Y Z, (∀ i < n, Y i = Z i) → Q n Y = Q n Z := by
    intro n Y Z he
    unfold Q
    rw [source_eq T W B he]
  have hs (n) (Y : Coeff N) (hy : ∀ i < n, Rapid (region T) K (Y i)) :
      ∃ Z, Rapid (region T) K Z ∧ Q n Y Z :=
    principal_solve q.geo hv q.label hw (source_rapid q hw hb hy)
  obtain ⟨Y,hy,he⟩ := recursion (fun _ => Rapid (region T) K) Q hd hs
  refine ⟨Y,hy,fun n x hx => (he n x hx).1,fun x hx w h => (he 0 x hx).2 w ?_⟩
  simpa [sourceAt,drag] using h


end Corner.Slow
