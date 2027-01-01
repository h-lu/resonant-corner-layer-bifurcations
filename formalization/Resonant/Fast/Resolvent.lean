module
public import Resonant.Fast.Vary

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
variable {G₀ : ℕ → X B}

variable {A : ℝ → X B} {l : ℝ → ℝ}

lemma project_solution (hs : LineAt h ((h^2)⁻¹ • z₀) b v₀ r)
    (hf : Forced ((h^2)⁻¹ • z₀) u₀ ((h^2)⁻¹ • f₀)) :
    remove v₀ u₀ = right h ((h^2)⁻¹ • z₀) b v₀ f₀ := by
  apply hs.unique (remove_pair hs.unit _)
  rw [← map_smul]
  exact forced_sub_proj hs.line.mode.fixed hf

lemma along_inverse (hh : ∀ᶠ t in 𝓝 (0:ℝ),
      LineAt h ((h^2)⁻¹ • Z₁ t) (l t) (V₁ t) r)
    (he : ∀ᶠ t in 𝓝 (0:ℝ), A t = right h ((h^2)⁻¹ • Z₁ t) (l t) (V₁ t) g₀)
    (hz : HasDerivAt Z₁ z₀ 0) (hv : HasDerivAt V₁ v₀ 0) (hw : HasDerivAt A w₀ 0) :
    w₀ = right h ((h^2)⁻¹ • Z₁ 0) (l 0) (V₁ 0)
      ((0 - (pair B (V₁ 0) g₀ • v₀ + pair B v₀ g₀ • V₁ 0)) - z₀*A 0) -
        pair B v₀ (A 0) • V₁ 0 := by
  have h₁ : ∀ᶠ t in 𝓝 (0:ℝ), Forced ((h^2)⁻¹ • Z₁ t) (A t) ((h^2)⁻¹ • remove (V₁ t) g₀) ∧
      pair B (V₁ t) (A t) = 0 := by
    filter_upwards [hh,he] with t ht hi
    rw [hi]
    exact ⟨ht.solve g₀,ht.orth g₀⟩
  have hi := (PulsePrep.general_product (pair B) hv hw).unique
    ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq (h₁.mono fun _ hi => hi.2))
  have h₂ : HasDerivAt (fun t => pair B (V₁ t) g₀) (pair B v₀ g₀) 0 := by
    simpa using PulsePrep.general_product (pair B) hv (hasDerivAt_const 0 g₀)
  have h₃ := ((hasDerivAt_const (0:ℝ) g₀).sub (h₂.smul hv)).const_smul (h^2)⁻¹
  have ht := forced_deriv (h₁.mono fun _ hi => hi.1) (hz.const_smul (h^2)⁻¹) hw h₃
  rw [smul_mul_assoc,← smul_sub] at ht
  rw [← project_solution hh.self_of_nhds ht,remove_apply,← sub_add_eq_sub_sub,
    ← add_smul,add_comm,hi,zero_smul,sub_zero]



lemma line_at (s : Slice B (p.dataAt B.d r₀) (adjusted p B.d A₀ i r₀) (Ξ i r₀).toRealChart
    (p.H i) p.L T₀ 0) :
    LineAt (p.H i) ((p.H i^2)⁻¹ • potential B p A₀ i r₀) ((Ξ i r₀).b 0) (vectorAt B Ξ i r₀)
      (3*p.H i^p.L/4) := by
  simpa only [potD,time_zero] using! s.line_at

lemma reduced (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (i : ℕ) (r : Controls) :
    reducedAt B p A₀ Ξ i r = right (p.H i) ((p.H i^2)⁻¹ • potential B p A₀ i r)
      ((Ξ i r).b 0) (vectorAt B Ξ i r) := by
  rw [reducedAt,opD,potD,time_zero]
  rfl

lemma image_deriv (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hl : Label B.d D) (ch : Charts B p A₀ Ξ γ T₀ pwr) (hg : LocalInput B D p.H G₀) :
    ∀ᶠ j in (indexed q.built.1 ControlLine).l,
      let w := point (image B p A₀ Ξ G₀) j
      let v := point (vectorAt B Ξ) j
      let v' := Control.slope (vectorAt B Ξ) j
      let z' := Control.slope (potential B p A₀) j
      Control.slope (image B p A₀ Ξ G₀) j =
        point (reducedAt B p A₀ Ξ) j
          ((0 - (pair B v (G₀ j.1) • v' + pair B v' (G₀ j.1) • v)) - z'*w) -
        pair B v' w • v := by
  have hh := q.built.1
  have hs : ∀ᶠ j in (indexed hh ControlLine).l, ∀ᶠ t in 𝓝 (0:ℝ),
      LineAt (p.H j.1) ((p.H j.1 ^ 2)⁻¹ • line (potential B p A₀) j t)
        ((Ξ j.1 (alongControl j.2 t)).b 0) (line (vectorAt B Ξ) j t) (3*p.H j.1^p.L/4) := by
    apply indexed_iff.mpr
    filter_upwards [ch.slices hh] with i hi j
    filter_upwards [hi _ _ j.1.2 j.2.2] with t ht
    exact line_at ht
  filter_upwards [hs,(ch.vector hh).diff hh,(image_poly hh ch hg).diff hh,variation q hl ch]
    with j hs hv hw hz
  have he := along_inverse (g₀ := G₀ j.1) (l := fun t => (Ξ j.1 (alongControl j.2 t)).b 0)
    hs (Eventually.of_forall (fun t => congrArg (· (G₀ j.1)) (reduced B p A₀ Ξ j.1 _)))
    hz.1 hv hw
  simp only [line_zero,alongControl,FiniteMean.move_zero] at he
  dsimp only [Control.point]
  rw [reduced]
  exact he



theorem inverse_flat (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hL : 0 < p.L)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (hg : LocalInput B D p.H G₀) :
    FlatDeriv p.H (image B p A₀ Ξ G₀) := by
  have hh := q.built.1
  have h₁ := (ch.vector hh).cost hh
  have h₂ := (stable hh hf ch).cost hh
  have h₃ := (image_poly hh ch hg).cost hh
  have h₄ := hg.1.cost hh
  have h₅ := h₂.smul (pair_left h₁ h₄)
  have h₆ := mult_cost (pair_left h₂ h₄) h₁
  have h₇ := ((Away.Cost.zero (indexed hh ControlLine) true).sub
    (h₅.add h₆)).sub (product_flat q hv hl hL ch hg)
  have h₈ := apply_right ((ch.inverse hh).cost hh) h₇
  have h₉ := mult_cost (pair_left h₂ h₃) h₁
  exact (image_poly hh ch hg).flat hh ((h₈.sub h₉).congr (image_deriv q hl ch hg))


end Corner.Fast
