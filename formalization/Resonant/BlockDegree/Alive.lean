module
public import Resonant.BallZero.Stability
public import Resonant.PacketParts.Parts

@[expose] public noncomputable section
namespace Corner.BlockDegree
open Set Filter Topology Metric 
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open BallZero PacketParts
open CenterRank (single)
variable {k n m j r : ℕ} {x y : E k} {a b c h t ε K J T S : ℝ}
  {q : Fin r → ℕ} {D : ∀ l, E k →L[ℝ] E (q l)}
  {v : Normal} {M : Fin r → Cylinder} {A : Set ℝ}
  {e : Fin k → Packet r} {e₀ : ∀ l, Fin (q l) → Packet 1}
  {Φ : E k → ℝ} {F : ∀ l, E (q l) → ℝ} {l : Fin r}

structure Alive (Φ : E k → ℝ) (a : ℝ) : Prop extends Fourth Φ where
  hom : ∃ H : ℝ → E k → E k, Continuous (Function.uncurry H) ∧
    ∀ x, H 0 x = gradient Φ x ∧ H 1 x = x ∧ (x ≠ 0 → ∀ t ∈ Icc 0 1, H t x ≠ 0)
  lower : ∀ x, ‖x‖ = 1 → a ≤ ‖gradient Φ x‖

lemma Alive.all (H : Alive Φ a) (x : E k) : a * ‖x‖^3 ≤ ‖gradient Φ x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h := norm_pos_iff.mpr hx
  have hl := H.lower (‖x‖⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h.ne'])
  rw [H.cubic,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_pow,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hl
  exact hl

lemma Alive.strong (H : Alive Φ a) : Strong Φ a := by
  obtain ⟨H₀,hc,hn⟩ := H.hom
  refine ⟨H.toFourth,⟨H₀,hc.continuousOn,fun x _ =>
    ⟨(hn x).1,(hn x).2.1,fun hx => (hn x).2.2 ?_⟩⟩,H.lower⟩
  exact fun he => by simp [he] at hx

lemma positive (H : Fourth Φ) (ha : 0 < a)
    (hp : ∀ x, ‖x‖ = 1 → a ≤ 4*Φ x) : Alive Φ a := by
  have hh := BallZero.positive H (fun x hx => by linarith [hp x hx]) hp
  let G (t : ℝ) (x : E k) := (1-t) • gradient Φ x + t • x
  refine ⟨H,⟨G,?_,fun x => ⟨by simp [G],by simp [G],?_⟩⟩,hh.lower⟩
  · have hc := H.regular.continuous
    unfold Function.uncurry G
    fun_prop
  intro hx t ht he
  have h := norm_pos_iff.mpr hx
  have h₀ := hp (‖x‖⁻¹ • x) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h.ne'])
  rw [H.scale] at h₀
  have h₁ : 0 < Φ x :=
    pos_of_mul_pos_left (show 0 < Φ x * ‖x‖⁻¹ ^ 4 by linarith) (by positivity)
  have hid := congrArg (fun y => ⟪y,x⟫) he
  simp only [G,inner_add_left, real_inner_smul_left,H.euler, real_inner_self_eq_norm_sq,
    inner_zero_left] at hid
  rcases ht.2.eq_or_lt with rfl|ht'
  · simp [G,hx] at he
  have hb := sub_pos.mpr ht'
  have ht₀ := ht.1
  exact (show 0 < (1-t)*(4*Φ x) + t*‖x‖^2 by positivity).ne' hid

end Corner.BlockDegree
