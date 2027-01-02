module
public import Resonant.Fast.Peak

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

open Locality FiniteMean
lemma equation (hs : Slice B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) Φ (p.H i) p.L T₀ 0)
    (hx : x ∈ B.d.closed) :
    p.H i ^ 2 * Lap (Φ.ψ 0) x = (Slow.frozen B.d p A₀ i r₀ x - Φ.b 0)*Φ.ψ 0 x := by
  have he := mode_eq hs.physical.ok hs.time hs.regular.field
    (hs.common.mode.mp hs.frame.2.2.1) (x := x) hx
  simpa only [timeH,Real.exp_zero,mul_one] using! he

lemma correction (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hd : Geometry d) (hl : Label d D) (i : ℕ) (hr : Box r₀) :
    SupLE d (Slow.frozen d p A₀ i r₀ - Z d V (p.H i)) (2*p.H i) := by
  have hh := q.built.1
  have hp := hh.1 i
  intro x hx
  rw [Pi.sub_apply,Slow.potential_eq q.past hh,add_sub_cancel_left,abs_mul,
    abs_of_pos (by positivity : 0 < 2/p.H i)]
  exact (mul_le_mul_of_nonneg_left ((Slow.correction q.past hh hd hl hr hr i).2.1 x hx)
    (by positivity : 0 ≤ 2/p.H i)).trans_eq (by field_simp)

lemma confine (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D) :
    ∃ δ > 0, ∃ c > 0, ∀ᶠ i in atTop, ∀ r, Box r → ∀ x ∈ d.closed,
      Slow.frozen d p A₀ i r x ≤ 2*δ → x ∈ strip d D (c*p.H i) := by
  obtain ⟨b,hb,c,hc,he⟩ := Locality.confine hd hv hl q.baseline.ref
  have hh := q.built.1
  refine ⟨b,hb,c,hc,?_⟩
  filter_upwards [(center_limit hh).eventually he,hh.2.2.eventually (gt_mem_nhds hb)]
    with i hi ht r hr x hx hp
  have he := correction q hd hl i hr x hx
  rw [Pi.sub_apply] at he
  exact hi _ hx (by linarith [abs_le.mp he])

lemma global (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hd : Geometry d) (hl : Label d D) :
    ∃ C > 0, ∀ᶠ i in atTop, ∀ r, Box r → SupLE d (Slow.frozen d p A₀ i r) (C/p.H i) := by
  obtain ⟨b,hb,he⟩ := Slow.large_scale hd q.baseline.ref.2.2.1
  have hh := q.built.1
  refine ⟨b+2,by positivity,?_⟩
  filter_upwards [(center_limit hh).eventually (he.and RefBuild.small)]
    with i hi r hr x hx
  have ht := hh.1 i
  have h₁ := correction q hd hl i hr x hx
  rw [Pi.sub_apply] at h₁
  rw [add_div]
  refine le_trans (abs_sub_abs_le_abs_sub _ _ |>.trans h₁ |>.trans ?_ |>
    sub_le_iff_le_add.mp) (by rw [add_comm]; exact add_le_add (hi.1 _ hx) le_rfl)
  rw [le_div_iff₀ ht]
  nlinarith [hi.2.2]



theorem vector_bound (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hL : 0 < p.L)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    ∀ᶠ i in atTop, ∀ r, Box r → ‖vectorAt B Ξ i r‖ ≤ cap N*(p.H i)^(-(N:ℝ)) := by
  obtain ⟨b,hb,c,hc,he⟩ := confine q hv B.ok hl
  obtain ⟨C,hC,hg⟩ := global q B.ok hl
  have hh := q.built.1
  have ht := hh.2.2
  have h₀ : Tendsto (fun i => p.H i ^ p.L) atTop (𝓝 0) := by
    simpa [Real.zero_rpow hL.ne'] using ht.rpow_const (Or.inr hL.le)
  have h₁ (a) : Tendsto (fun i => p.H i ^ 2 + a*p.H i) atTop (𝓝 0) := by
    simpa using (ht.pow 2).add (ht.const_mul a)
  filter_upwards [he,hg,Drift.at_zero ch hh,(h₁ c).eventually (gt_mem_nhds B.ok.tube.1),
    (h₁ C).eventually (gt_mem_nhds zero_lt_one),
    h₀.eventually (gt_mem_nhds (lt_min hb zero_lt_one))]
    with i hi hj hs h₁ h₂ h₃ r hr
  have h := (hs _ hr).slice
  have h₄ := h.center
  have hp := hh.1 i
  refine estimate (g := fun x => Slow.frozen B.d p A₀ i r x - (Ξ i r).b 0)
    hp hl h.frame.2.2.1.1 h.line_at.unit h.vec_real (fun _ hx => equation h hx)
    (fun x hx => ?_) (fun x hx hz => hi _ hr _ hx ?_) h₁
  · have he : |(Ξ i r).b 0| ≤ 1 := by linarith [(lt_min_iff.mp h₃).2]
    refine (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (hj r hr x hx) he))
      (sq_nonneg _)).trans ?_
    rw [mul_add,mul_one,show p.H i ^ 2 * (C / p.H i) = C*p.H i by field_simp,add_comm]
    exact h₂.le
  linarith [(lt_min_iff.mp h₃).1,le_abs_self ((Ξ i r).b 0)]


end Corner.Fast
