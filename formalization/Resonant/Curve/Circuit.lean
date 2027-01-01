module
public import Resonant.Curve.Cover
public import Corner.Cylinder

@[expose] public noncomputable section
namespace Corner.Curve
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {d : Data 2} {D : Set (E 2)} {T : Collar d}
  {x y w e : E 2} {f : Field 2} {g u : ℝ → E 2} {F : E 2 → E 2}
  {a b c r s t h ρ z : ℝ} {v : Normal}


structure Circuit (d : Data 2) (D : Set (E 2)) (g : ℝ → E 2) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  smooth : ContDiff ℝ ∞ g
  periodic : Function.Periodic g period
  inj : InjOn g (Ico 0 period)
  range_eq : range g = D
  equation : ∀ s, deriv g s = ρ⁻¹ • tangent d (g s)

lemma period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos

theorem circuit (hd : Geometry d) (hD : Label d D) (hc : IsConnected D) :
    ∃ g ρ, Circuit d D g ρ := by
  obtain ⟨T⟩ := collar hd
  obtain ⟨F,H⟩ := field hd T
  obtain ⟨g,a,hg,he,ha,hp,hi⟩ := (H.regular hd hD).closed (Locality.label_compact hd hD) hc
  let ρ := period/a
  have hr : 0 < ρ := div_pos period_pos ha
  have ht : ρ⁻¹ * period = a := by unfold ρ; rw [inv_div,div_mul_cancel₀ _ period_pos.ne']
  have hdg := hg.smooth H.ready
  refine ⟨fun t => g (ρ⁻¹*t),ρ,hr,hdg.comp (contDiff_const.mul contDiff_id),?_,?_,?_,?_⟩
  · intro t
    simp only [mul_add,ht,hp _]
  · have hm : MapsTo (fun t => ρ⁻¹ * t) (Ico 0 period) (Ico 0 a) := by
      intro t h
      exact ⟨mul_nonneg (inv_pos.mpr hr).le h.1,
        (mul_lt_mul_of_pos_left h.2 (inv_pos.mpr hr)).trans_eq ht⟩
    intro s hs t ht he
    exact mul_left_cancel₀ (inv_pos.mpr hr).ne' (hi (hm hs) (hm ht) he)
  · rw [← he]
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨s,rfl⟩
      exact ⟨ρ*s,by simp only [inv_mul_cancel_left₀ hr.ne']⟩
  · intro s
    have hv : g (ρ⁻¹*s) ∈ d.surface := hD.1 (he ▸ mem_range_self _)
    have hh := (hg (ρ⁻¹*s)).scomp s ((hasDerivAt_id' s).const_mul ρ⁻¹)
    rw [H.agrees _ hv,mul_one] at hh
    exact hh.deriv

lemma Circuit.on (hD : Label d D) (h : Circuit d D g ρ) (s : ℝ) : g s ∈ d.surface :=
  hD.1 (h.range_eq ▸ mem_range_self s)

lemma Circuit.speed (hd : Geometry d) (hD : Label d D) (h : Circuit d D g ρ) (s : ℝ) :
    ‖deriv g s‖ = length d (g s) / ρ := by
  rw [h.equation,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.pos),magnitude hd (h.on hD s),
    div_eq_inv_mul]


end Corner.Curve
