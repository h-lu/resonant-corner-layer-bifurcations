module
public import Resonant.Fast.Ball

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

def cap (N : ℕ) := 2 / Real.sqrt (radius N ^ N * omega N)

lemma cap_pos (N : ℕ) : 0 < cap N := by
  have := Outside.omega_pos N
  have := radius_pos N
  unfold cap
  positivity

lemma scale (hh : 0 < h)
    (he : (radius N*h^2)^N * omega N * (C/2)^2 ≤ 1) :
    C ≤ cap N * h^(-(N:ℝ)) := by
  have hr := radius_pos N
  have hw := Outside.omega_pos N
  have ht := Real.sqrt_pos.mpr (mul_pos (pow_pos hr N) hw)
  rw [cap,Real.rpow_neg hh.le,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),
    le_div_iff₀ ht]
  apply le_of_sq_le_sq _ zero_le_two
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  rw [mul_pow,← pow_mul, mul_comm 2 N,pow_mul] at he
  nlinarith only [he]

lemma domain (hd : Geometry d) (hl : Label d D) (hx : x ∈ Locality.strip d D r)
    (hr : h^2+r < d.r₀) : closedBall x (h^2) ⊆ d.Ω := by
  obtain ⟨T⟩ := Outside.collar hd
  obtain ⟨y,hy,t,ht,rfl⟩ := hx
  intro z hz
  refine (T.local_info _ ((infDist_le_dist_of_mem (hl.1 hy)).trans_lt ?_)).1
  exact (dist_triangle _ (d.atR y t) _).trans_lt
    ((add_le_add (mem_closedBall.mp hz) ((Outside.tube_distance hd (hl.1 hy) t).trans_le
      (abs_le.mpr ht))).trans_lt (hr.trans T.radius))

lemma estimate (hh : 0 < h) (hl : Label B.d D) (hf : ClassicalField B.d f)
    (hn : pair B u₀ u₀ = 1) (hu : Realizes B f u₀)
    (he : ∀ x ∈ B.d.closed, h^2*Lap f x = g x * f x)
    (hg : ∀ x ∈ B.d.closed, h^2*|g x| ≤ 1)
    (hc : ∀ x ∈ B.d.closed, g x ≤ 0 → x ∈ Locality.strip B.d D r)
    (hr : h^2+r < B.d.r₀) : ‖u₀‖ ≤ cap N*h^(-(N:ℝ)) := by
  have hp := cap_pos N
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro z
  obtain ⟨x,hx,ht⟩ := B.ok.compact.exists_isMaxOn ⟨z,z.2⟩ (Counting.cont hf).abs
  have hm (y) (hy : y ∈ B.d.closed) : |f y| ≤ |f x| := ht hy
  rw [← hu z,Real.norm_eq_abs]
  refine (hm _ z.2).trans ?_
  by_cases h₀ : f x = 0
  · rw [h₀,abs_zero]; positivity
  have h₁ := peak_product B.ok hx hf hm
  have h₂ : g x ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (sq_pos_of_ne_zero h₀)
    rw [sq,← mul_assoc,← he _ hx,mul_assoc,mul_comm (Lap _ _)]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h₁
  have hD := domain B.ok hl (hc x hx h₂) hr
  have h₃ : ball x (radius N*h^2) ⊆ B.d.Ω :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (mul_le_of_le_one_left (sq_nonneg h) (radius_le N)))).trans hD
  have h₄ : ∀ y ∈ closedBall x (h^2), ContDiffAt ℝ 2 f y ∧
      |f y| ≤ |f x| ∧ (h^2)^2 * |Lap f y| ≤ |f x| := by
    intro y hy
    have hc' := subset_closure (hD hy)
    refine ⟨hf.1 y hc',hm y hc',?_⟩
    have he' := congrArg abs (he y hc')
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg h)] at he'
    rw [sq (h^2),mul_assoc,he',← mul_assoc]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg y hc')).trans (hm y hc')
  apply scale hh
  have h₅ := Away.mean_lower (u := u₀) (mul_pos (radius_pos N) (pow_pos hh 2)) h₃
    (half_pos (abs_pos.mpr h₀)).le
  refine (h₅ ?_).trans_eq (by rw [pair_one hn,one_pow])
  intro y hy
  rw [extn_eq _ (subset_closure (h₃ hy)),← hu ⟨y,subset_closure (h₃ hy)⟩]
  simpa only [sub_half] using! spread (abs_pos.mpr h₀) (pow_pos hh 2) h₄ hy


end Corner.Fast
