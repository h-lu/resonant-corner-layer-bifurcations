module
public import Resonant.Fast.Weighted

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

lemma coupled (ha : 0 < a) (hg : 2*a ≤ c) (he : h^2*s = c*t + a*b) (hb : |b| < |t|) :
    a*t^2 ≤ h^2*(t*s) := by
  rw [mul_left_comm,he]
  have h₁ : -(t^2) ≤ t*b := by
    rw [neg_le]
    exact (neg_le_abs _).trans (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hb.le (abs_nonneg t)).trans_eq (by rw [← sq,sq_abs]))
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,
    mul_le_mul_of_nonneg_right hg (sq_nonneg t)]

lemma system {S : Set (E N)} (ha : 0 < a) (hb : b ≤ a)
    (hu : ClassicalField d u) (hψ : ClassicalField d ψ)
    (hm : SupLE d u R) (hn : SupLE d ((s/a) • ψ) R)
    (he : ∀ x ∈ d.closed, h^2*Lap ψ x = (g x - b)*ψ x)
    (hc : ∀ x ∈ d.closed, x ∉ S → 2*a ≤ g x ∧ h^2*Lap u x = g x*u x+s*ψ x) :
    System d h a R S u := by
  refine ⟨hu,hm,_,smul_field hψ _,hn,fun x hx hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := hc _ hx hs
  have h₃ : a*(ψ x)^2 ≤ h^2*(ψ x*Lap ψ x) := by
    rw [mul_left_comm,he x hx]
    linarith only [mul_le_mul_of_nonneg_right (show a ≤ g x - b by linarith) (sq_nonneg (ψ x))]
  constructor
  · rw [show Lap ((s/a) • ψ) x = s/a*Lap ψ x from Zoom.lap_mul _ (hψ.1 x hx)]
    simp only [Pi.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (s/a))]
  intro ht
  apply coupled ha h₁ _ ht
  rw [h₂,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_div_cancel₀ _ ha.ne']

lemma normalized_eq (hh : 0 < h) (he : P d h f u x = t) :
    h^2*Lap u x = (2*(f x-d.p x)/h)*u x - t := by
  rw [P,div_eq_iff hh.ne',Lin] at he
  field_simp
  linarith



lemma classical_solution (hs : Slice B d U Φ h L T₀ t)
    (hg : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 g x) (hr : Realizes B g g₀) :
    ∃ u, ClassicalField B.d u ∧ Realizes B u (opD B d U Φ h t g₀) ∧ ∀ x ∈ B.d.closed,
      timeH h t ^ 2 * Lap u x = Z d U (timeH h t) x * u x -
        (g x - pair B (vecD B Φ t) g₀ * Φ.ψ t x) := by
  have hi := hs.isolation (v := vecD B Φ t) hs.vec_real
  let l := pair B (vecD B Φ t) g₀
  let G := fun x => g x - l * Φ.ψ t x
  have hc : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 G x := fun x hx =>
    (hg _ hx).sub (contDiffAt_const.mul
      ((hs.frame.2.2.1.1.1 _ (hs.closed.symm ▸ hx)).of_le (by decide)))
  have he : Realizes hs.physical G (remove (B := hs.physical) (vecD B Φ t) g₀) := by
    intro x
    let y : B.d.closed := ⟨x.val,x.property⟩
    change G y = g₀ y - pair (alter B hs.mean) (vecD B Φ t) g₀ * vecD B Φ t y
    have hq : pair hs.physical (vecD B Φ t) g₀ = l :=
      congrArg (fun P : X B →L[ℝ] X B →L[ℝ] ℝ => P (vecD B Φ t) g₀) (pair_alter hs.mean)
    exact congrArg₂ (· - ·) (hr y) (congrArg₂ (· * ·) hq.symm (hs.vec_real y))
  have ht := hi.equation hs.regular.potential g₀
  obtain ⟨u,hu,hw,h₀⟩ := ht.classical hs.time hs.regular.field hs.regular.spectrum.base_eq hc he
  refine ⟨u,hu,?_,fun x hx => ?_⟩
  · rw [hs.op_eq]
    exact hw
  have h₁ := normalized_eq hs.time (h₀ ⟨x,hx⟩)
  rw [← he ⟨x,hx⟩] at h₁
  exact h₁

lemma build (hs : Slice B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) Φ (p.H i) p.L T₀ 0)
    (hg : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 g x) (hr : Realizes B g g₀)
    (ha : 0 < a) (hb : Φ.b 0 ≤ a) (S : Set (E N))
    (hc : ∀ x ∈ B.d.closed, x ∉ S → 2*a ≤ Slow.frozen B.d p A₀ i r₀ x ∧ g x = 0)
    (h₁ : ‖opD B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) Φ (p.H i) 0 g₀‖ ≤ R)
    (h₂ : ‖(pair B (vecD B Φ 0) g₀ / a) • vecD B Φ 0‖ ≤ R) :
    ∃ u, Realizes B u (opD B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) Φ (p.H i) 0 g₀) ∧
      System B.d (p.H i) a R S u := by
  obtain ⟨u,hu,he,ht⟩ := classical_solution hs hg hr
  simp only [time_zero] at ht
  have h₃ := hs.vec_real.smul (pair B (vecD B Φ 0) g₀ / a)
  refine ⟨u,he,system (s := pair B (vecD B Φ 0) g₀) ha hb hu hs.frame.2.2.1.1 ?_ ?_
    (fun _ hx => equation hs hx) ?_⟩
  · intro x hx
    rw [he ⟨x,hx⟩,← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm ..).trans h₁
  · intro x hx
    rw [h₃ ⟨x,hx⟩,← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm ..).trans h₂
  intro x hx hk
  refine ⟨(hc x hx hk).1,?_⟩
  rw [ht x hx,(hc x hx hk).2,zero_sub,sub_neg_eq_add]
  rfl


end Corner.Fast
