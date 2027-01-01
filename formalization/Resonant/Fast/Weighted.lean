module
public import Resonant.Fast.Projection

@[expose] public noncomputable section
namespace Corner.Fast
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
open Zoom
variable {δ : ℝ}
open Locality Outside
variable {R R₀ : ℝ}

lemma peak (hf : Neutral d f) (hd : Geometry d) (hu : ClassicalField d u)
    (hx : x ∈ d.closed) (hne : (f^k*u) x ≠ 0)
    (hp : ∀ y ∈ d.closed, |(f^k*u) y| ≤ |(f^k*u) x|)
    (he : a*(u x)^2 ≤ h^2*(u x*Lap u x)) :
    (f x)^2 * a ≤ h^2 * expense f k x := by
  have ht := lap_critical hf.smooth.contDiffAt (hu.1 _ hx) (hf.critical hd hx hp)
  have hl := peak_product hd hx ((hf.power k).times hu) hp
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hne)
  have h₁ := mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (f x)^2 * ((f x)^k)^2)
  have h₂ := mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ h^2 * (f x)^2)
  simp only [Pi.mul_apply,Pi.pow_apply] at ht h₁ h₂ ⊢
  linear_combination h₁ + h₂ - h^2*f x^k*u x * ht

lemma weighted_bound (hf : Neutral d f) (hd : Geometry d) (k : ℕ) (ha : 0 < a) (c : ℝ) :
    ∃ C > 0, ∀ h > 0, ∀ u, ClassicalField d u → ∀ M ≥ 0, SupLE d u M →
      (∀ x ∈ d.closed, c*h < |f x| → (C*h)^k * M < |f x|^k * |u x| →
        a*(u x)^2 ≤ h^2*(u x*Lap u x)) →
      ∀ x ∈ d.closed, |f x|^k * |u x| ≤ (C*h)^k * M := by
  obtain ⟨L,hL⟩ := hd.compact.exists_bound_of_continuousOn
    (expense_cont hf.smooth k).continuousOn
  let C := |c| + Real.sqrt (L/a) + 1
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro h hh u hu M hM hsup he x hx
  obtain ⟨y,hy,hp⟩ := hd.compact.exists_isMaxOn ⟨x,hx⟩
    (Nonlinear.classical_cont ((hf.power k).times hu)).abs
  rw [← abs_pow,← abs_mul,← Pi.pow_apply,← Pi.mul_apply]
  refine le_trans (show _ ≤ |(f^k*u) y| from hp hx) ?_
  by_contra! hg
  have hn : (f^k*u) y ≠ 0 := abs_pos.mp (lt_of_le_of_lt (by positivity) hg)
  rw [Pi.mul_apply,Pi.pow_apply,abs_mul,abs_pow] at hg
  have hy' : C*h < |f y| := lt_of_not_ge fun h =>
    hg.not_ge (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h _) (hsup _ hy)
      (abs_nonneg _) (by positivity))
  have hu' := he _ hy (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show c ≤ C by unfold C; linarith [le_abs_self c,Real.sqrt_nonneg (L/a)]) hh.le) hy') hg
  have hi := peak hf hd hu hy hn (fun _ h => hp h) hu'
  have hl : expense f k y ≤ L := (le_abs_self _).trans (by simpa using hL y hy)
  have ht : (|f y|/h)^2 ≤ L/a := by
    rw [div_pow,sq_abs,div_le_div_iff₀ (by positivity) ha]
    exact hi.trans (by rw [mul_comm L]; gcongr)
  exact hy'.not_ge ((div_le_iff₀ hh).mp
    ((Real.le_sqrt_of_sq_le ht).trans (by unfold C; linarith [abs_nonneg c])))



structure System (d : Data N) (h a M : ℝ) (S : Set (E N)) (u : Field N) : Prop where
  classical : ClassicalField d u
  size : SupLE d u M
  coupled : ∃ ψ, ClassicalField d ψ ∧ SupLE d ψ M ∧
    ∀ x ∈ d.closed, x ∉ S →
      a*ψ x^2 ≤ h^2*(ψ x*Lap ψ x) ∧
      (|ψ x| < |u x| → a*u x^2 ≤ h^2*(u x*Lap u x))

lemma coupled_bound (hf : Neutral d f) (hd : Geometry d) (k : ℕ) (ha : 0 < a) (c : ℝ) :
    ∃ C > 0, ∀ h > 0, ∀ M ≥ 0, ∀ S, (∀ x ∈ S, |f x| ≤ c*h) → ∀ u, System d h a M S u →
      ∀ x ∈ d.closed, |f x|^k * |u x| ≤ (C*h)^k * M := by
  obtain ⟨C,hC,ht⟩ := weighted_bound hf hd k ha c
  refine ⟨C,hC,fun h hh M hM S hs u hu => ?_⟩
  obtain ⟨ψ,hψ,hb,hk⟩ := hu.coupled
  have h₁ := ht h hh ψ hψ M hM hb (fun x hx he _ =>
    (hk _ hx (fun h => he.not_ge (hs _ h))).1)
  refine ht h hh u hu.classical M hM hu.size (fun x hx he hg =>
    (hk _ hx (fun h => he.not_ge (hs _ h))).2 ?_)
  exact lt_of_mul_lt_mul_left ((h₁ _ hx).trans_lt hg) (by positivity)

theorem exterior (hd : Geometry d) (hl : Label d D) (ha : 0 < a) (c : ℝ) (n : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ M ≥ 0, ∀ u, System d h a M (strip d D (c*h)) u →
      ∀ x ∈ d.closed, x ∉ coreTube d D h → |u x| ≤ h^n*M := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨b,hb,hb'⟩ := exists_between hd.tube.1
  obtain ⟨r,hr,hr'⟩ := exists_between hb
  obtain ⟨f,hf⟩ := cut hd hl hr hr' hb'
  obtain ⟨hp,hq⟩ := hf.weights hd hl T
  obtain ⟨P,hP,hp'⟩ := coupled_bound hp hd (2*(n+1)) ha c
  obtain ⟨Q,hQ,hq'⟩ := coupled_bound hq hd (2*(n+1)) ha c
  have he {k : ℝ} (hk : 0 < k) (l : ℝ) : ∀ᶠ h in 𝓝[>] (0:ℝ), l*h ≤ k := by
    have ht : Tendsto (fun h : ℝ => l*h) (𝓝[>] 0) (𝓝 0) :=
      by simpa using (continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)
        |>.const_mul l |>.tendsto
    exact ht.eventually (Iic_mem_nhds hk)
  filter_upwards [he hr c,he one_pos ((2*P)^(2*(n+1))),he one_pos ((2*Q)^(2*(n+1))),
    Ioo_mem_nhdsGT one_pos] with h ht h₁ h₂ hh M hm u hu x hx hx'
  rcases hf.large hl T (Real.sqrt_le_one.mpr hh.2.le) hx' with h|h
  · exact release hh.1 hP h (abs_nonneg _) h₁ hm (hp' _ hh.1 _ hm _
      (fun _ hy => (hf.small hl T ht hy).1) _ hu _ hx)
  exact release hh.1 hQ h (abs_nonneg _) h₂ hm (hq' _ hh.1 _ hm _
    (fun _ hy => (hf.small hl T ht hy).2) _ hu _ hx)


end Corner.Fast
