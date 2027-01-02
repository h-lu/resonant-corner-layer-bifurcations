module
public import Resonant.Tail.Shift

@[expose] public noncomputable section
namespace Corner.Tail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N i n k j m : ℕ} {p : Pulses N} {d : Data N} {Ξ : ℕ → Controls → ScalarChart N}
  {v : Normal} {U V : Family N} {D : Set (E N)} {Y : Set (Field N)}
  {a b c x y t ε η ξ δ ν h L q d₀ J₂ pwr γ T ρ p₀ B β : ℝ}
  {H : ℕ → ℝ} {z : Code} {r u : Controls} {A₀ : Past N}
  {F : ℕ → Controls → ℝ → ℂ → ℂ} {hh : Down p.H}

lemma term (p : Pulses N) (n : ℕ) (r : Controls) (i : ℕ) :
    (cut p n).term r i = p.term (pad n r) (index n i) := by
  funext x
  simp only [Pulses.term,H_eq,S_eq,nu_eq,pad_index]
  rfl

lemma absent (p : Pulses N) (r : Controls) (hj : j < n) :
    p.term (pad n r) j = 0 := by
  funext x
  simp [Pulses.term,pad,hj]

@[simp] lemma earlier (p : Pulses N) (d : Data N) (n i : ℕ) (r : Controls) :
    (cut p n).earlier d r i = p.earlier d (pad n r) (index n i) := by
  have he : ∑ j ∈ Finset.range n, p.term (pad n r) j = 0 :=
    Finset.sum_eq_zero fun _ hj => absent p r (Finset.mem_range.mp hj)
  simp only [Pulses.earlier,term,index,Finset.sum_range_add,he,zero_add]

@[simp] lemma data (p : Pulses N) (d : Data N) (n : ℕ) (r : Controls) :
    (cut p n).dataAt d r = p.dataAt d (pad n r) := by
  have he (x : E N) : ∑' i, (cut p n).term r i x = ∑' i, p.term (pad n r) i x := by
    simp only [term]
    apply (mono n).injective.tsum_eq (f := fun i => p.term (pad n r) i x)
    intro j hj
    have ht : n ≤ j := by
      by_contra! hn
      exact hj (by simp only [absent p r hn,Pi.zero_apply])
    exact ⟨j-n,Nat.add_sub_of_le ht⟩
  simp only [Pulses.dataAt,he]

@[simp] lemma reference (p : Pulses N) (d : Data N) (A₀ : Past N) (n i : ℕ) (r : Controls) :
    adjusted (cut p n) d (lift A₀ n) i r = adjusted p d A₀ (index n i) (pad n r) := by
  funext h
  simp only [adjusted,lift,data,earlier]

@[simp] lemma delta (p : Pulses N) (d : Data N) (n i : ℕ) (r : Controls) (h : ℝ) :
    deltaTail (cut p n) d i r h = deltaTail p d (index n i) (pad n r) h := by
  simp only [deltaTail,data,earlier]

lemma before (h : ∀ j < i, r j = u j) (n : ℕ) :
    ∀ j < index n i, pad n r j = pad n u j := by
  intro j hj
  unfold index at hj
  by_cases hk : j < n
  · simp [pad,hk]
  simpa only [pad,ite_eq_right hk] using h (j-n) (by omega)


end Corner.Tail
