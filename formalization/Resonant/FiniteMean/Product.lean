module
public import Resonant.FiniteMean.Span
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

lemma Agree.mul_right (he : Agree K F G) (V : Controls → Family N) :
    Agree K (F*V) (G*V) :=
  he.mono fun _ hi _ hx => (hi _ hx).mono fun _ hz u => congrArg (· * _) (hz u)

lemma Agree.mul_left (he : Agree K F G) (V : Controls → Family N) :
    Agree K (V*F) (V*G) := by
  rw [mul_comm V,mul_comm V]
  exact he.mul_right V

lemma Bound.mul (hf : Bound K a F) (hg : Bound K b G) : Bound K (a+b) (F*G) := by
  induction hf with
  | @term R U hr hu =>
    induction hg with
    | @term S V hs hv =>
      have he : atom R U * atom S V = atom (R*S) (U*V) := by
        funext u h x
        simp only [atom,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
        ring
      rw [he]
      exact .term (hr.mul hs) (hu.mul hv)
    | add _ _ i j => rw [mul_add]; exact i.add j
    | congr _ he i => exact i.congr (he.mul_left _)
  | add _ _ i j => rw [add_mul]; exact i.add j
  | congr _ he i => exact i.congr (he.mul_right _)

lemma Bound.times (hf : Bound K a F) (hg : Bound K b G) (hc : c ≤ a+b) :
    Bound K c (F*G) := (hf.mul hg).lower hc

lemma Bound.neg (hf : Bound K a F) : Bound K a (-F) := by
  have h₁ := Bound.const (const_est K 0 (-1))
  have he : (fun _ : Controls => fun _ : ℝ => fun _ : E N => (-1:ℝ)) = -1 := rfl
  rw [he] at h₁
  simpa using h₁.mul hf

lemma Bound.sub (hf : Bound K a F) (hg : Bound K a G) : Bound K a (F-G) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Bound.sum {ι : Type} {s : Finset ι} {T : ι → Controls → Family N}
    (ht : ∀ i ∈ s, Bound K a (T i)) : Bound K a (∑ i ∈ s, T i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero K a
  | @insert i s h ih =>
    rw [Finset.sum_insert h]
    exact (ht i (by simp)).add (ih fun j hj => ht j (Finset.mem_insert_of_mem hj))

lemma Bound.nice (hf : Bound K a F) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ u, ContDiffAt ℝ ∞ (joint (F u)) (h,x) := by
  induction hf with
  | @term R U _ hu =>
    filter_upwards [hu.smooth] with h hi x hx u
    exact (contDiffAt_const (c := R u)).mul (hi _ hx)
  | add _ _ i j =>
    filter_upwards [i,j] with h h₁ h₂ x hx u
    exact (h₁ x hx u).add (h₂ x hx u)
  | congr _ he i =>
    filter_upwards [i,he] with h h₁ h₂ x hx u
    exact (h₁ x hx u).congr_of_eventuallyEq ((h₂ _ hx).mono fun _ hz => (hz u).symm)

lemma Bound.finite_order (hf : Bound K a F) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ K, ∀ᶠ z in 𝓝 (h,x), ∀ u,
      ContDiffAt ℝ n (joint (F u)) z := by
  induction hf with
  | @term R U _ hu =>
    filter_upwards [hu.smooth] with h hi x hx
    filter_upwards [((hi _ hx).of_le (by simp : (n:ℕ∞ω) ≤ ∞)).eventually (by simp)] with z hz u
    exact (contDiffAt_const (c := R u)).mul hz
  | add _ _ i j =>
    filter_upwards [i,j] with h h₁ h₂ x hx
    filter_upwards [h₁ _ hx,h₂ _ hx] with z h₃ h₄ u
    exact (h₃ u).add (h₄ u)
  | congr _ he i =>
    filter_upwards [i,he] with h h₁ h₂ x hx
    filter_upwards [h₁ _ hx,eventually_eventually_nhds.mpr (h₂ _ hx)] with z h₃ h₄ u
    exact (h₃ u).congr_of_eventuallyEq (h₄.mono fun _ hz => (hz u).symm)


end Corner.FiniteMean
