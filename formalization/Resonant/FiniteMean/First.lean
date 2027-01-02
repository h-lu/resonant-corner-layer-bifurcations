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

section
variable {X B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {A : Set X}
  {f g : ℝ → X → B} {r : ℝ → ℝ} {v w : X → B}

lemma first_congr (hf : UniformFirst A f v)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), EqOn (g t) (f t) A) : UniformFirst A g v := by
  apply Directional.of_remainder
  intro ε hε
  filter_upwards [he,hf.2 ε hε] with t ht hb x hx
  rw [ht hx,he.self_of_nhds hx]
  exact hb _ hx

lemma first_add (hf : UniformFirst A f v) (hg : UniformFirst A g w) :
    UniformFirst A (fun t => f t + g t) (v+w) := by
  apply Directional.of_remainder
  intro ε hε
  filter_upwards [hf.2 _ (half_pos hε),hg.2 _ (half_pos hε)] with t h₁ h₂ x hx
  simp only [Pi.add_apply,smul_add]
  rw [show f t x + g t x - (f 0 x + g 0 x) - (t • v x + t • w x) =
    f t x - f 0 x - t • v x + (g t x - g 0 x - t • w x) by abel]
  exact (norm_add_le ..).trans ((add_le_add (h₁ x hx) (h₂ x hx)).trans_eq (by ring))

lemma first_mul (hr : HasDerivAt r a 0) (hb : ∀ x ∈ A, ‖v x‖ ≤ b) :
    UniformFirst A (fun t => r t • v) (a • v) := by
  apply Directional.of_remainder
  intro ε hε
  have hp : 0 < |b|+1 := by positivity
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at hr
  filter_upwards [hr (div_pos hε hp)] with t ht x hx
  simp only [zero_add,Real.norm_eq_abs,smul_eq_mul] at ht
  simp only [Pi.smul_apply,smul_smul,← sub_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul ht ((hb x hx).trans ((le_abs_self b).trans (le_add_of_nonneg_right
    zero_le_one))) (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

end

lemma variation_add {f g : ℝ → Field N} {v w : Field N} (hd : Geometry d)
    (hf : FieldVariation d d.closed f v) (hg : FieldVariation d d.closed g w) :
    FieldVariation d d.closed (fun t => f t + g t) (v+w) := by
  obtain ⟨hv,h₁,hr,hj,_⟩ := hf
  obtain ⟨hw,h₂,hs,hk,_⟩ := hg
  refine ⟨fun x hx => (hv x hx).add (hw x hx),first_add h₁ h₂,?_,?_,
    fun he => (strict_closure hd he).elim⟩
  · exact (hr.and hs).mono fun _ h x hx => (h.1 x hx).add (h.2 x hx)
  intro k
  have he : ∀ x ∈ d.closed, iteratedFDeriv ℝ k (v+w) x =
      (iteratedFDeriv ℝ k v + iteratedFDeriv ℝ k w) x :=
    fun x hx => iteratedFDeriv_add_apply ((hv _ hx).of_le (by simp)) ((hw _ hx).of_le (by simp))
  apply Directional.of_remainder
  intro ε hε
  filter_upwards [hr,hs,(first_add (hj k) (hk k)).2 ε hε] with t ht hu hh x hx
  rw [he x hx,iteratedFDeriv_add_apply ((ht x hx).of_le (by simp)) ((hu x hx).of_le (by simp)),
    iteratedFDeriv_add_apply ((hr.self_of_nhds x hx).of_le (by simp))
      ((hs.self_of_nhds x hx).of_le (by simp))]
  exact hh _ hx


end Corner.FiniteMean
