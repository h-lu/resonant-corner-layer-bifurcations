module
public import Resonant.Meridian.Extension

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}
variable {P : Problem S}
namespace Realization
variable (D : Realization v M h m) {r t₀ : graph D.scale.A}


lemma form_eq (hr : Represents r U) (ht : Represents t₀ V) :
    jetForm v M h m U V = ⟪r,D.prob.T t₀⟫_ℂ / (period:ℂ) := by
  rw [← D.form hr ht,mul_div_cancel_left₀ _ period_ne]

lemma homogeneous (hr : Represents r U) (ht : Represents t₀ V) :
    jetForm v M h m U V = (a:ℂ)*bracket U.val V.val ↔
      ⟪r,D.prob.T t₀⟫_ℂ = ⟪r,(a:ℂ) • dual D.scale (J D.scale.A t₀)⟫_ℂ := by
  rw [form_eq D hr ht,hr.val.bracket_eq ht.val,inner_scale_right,dual_pair,
    ← mul_div_assoc,div_left_inj₀ period_ne]

lemma forced (hr : Represents r U) (ht : Represents t₀ V) (hf : WaveL2 f) :
    jetForm v M h m U V = bracket U.val f ↔
      ⟪r,D.prob.T t₀⟫_ℂ = ⟪r,dual D.scale (rep f)⟫_ℂ := by
  rw [form_eq D hr ht,hr.val.bracket_eq (read hf),dual_pair,div_left_inj₀ period_ne]

lemma classical (hf : rapidWave f) : CMode v M h m a f ↔
    bracket f f = 1 ∧ D.prob.Eigen a (lift D.scale hf) := by
  constructor
  · rintro ⟨_,hn,he⟩
    refine ⟨hn,lift_test D.scale fun g hg => ?_⟩
    exact (D.homogeneous (lifted D.scale hg) (lifted D.scale hf)).mp (he g hg)
  · rintro ⟨hn,he⟩
    refine ⟨hf,hn,fun g hg => (D.homogeneous (lifted D.scale hg) (lifted D.scale hf)).mpr ?_⟩
    rw [show D.prob.T _ = _ from he]

lemma weak (hr : Represents r U) : FormMode v M h m a U ↔
    bracket U.val U.val = 1 ∧ D.prob.Eigen a r := by
  constructor
  · rintro ⟨_,hn,he⟩
    refine ⟨hn,lift_test D.scale fun g hg => ?_⟩
    exact (D.homogeneous (lifted D.scale hg) hr).mp (he _ (domain hg))
  · rintro ⟨hn,he⟩
    refine ⟨hr.domain D.scale,hn,fun W hw => (D.homogeneous (represent D.scale hw) hr).mpr ?_⟩
    rw [show D.prob.T _ = _ from he]

lemma solve (hr : Represents r U) (hf : WaveL2 f) :
    FormSolve v M h m f U ↔ D.prob.T r = dual D.scale (rep f) := by
  constructor
  · rintro ⟨_,he⟩
    exact lift_test D.scale fun g hg => (D.forced (lifted D.scale hg) hr hf).mp (he _ (domain hg))
  · intro he
    refine ⟨hr.domain D.scale,fun W hw => (D.forced (represent D.scale hw) hr hf).mpr ?_⟩
    rw [he]

include D in
lemma forward (hf : CMode v M h m a f) : FormMode v M h m a (waveJet f) :=
  (D.weak (lifted D.scale hf.1)).mpr ((D.classical hf.1).mp hf)

lemma backward (hreg : Regular D.prob) (hU : FormMode v M h m a U) :
    ∃ f, CMode v M h m a f ∧ U.same (waveJet f) := by
  have hr := represent D.scale hU.1
  obtain ⟨hn,he⟩ := (D.weak hr).mp hU
  obtain ⟨f,hf,hrep⟩ := hreg.eigen he
  have h := lift_ext (S := D.scale) hf hrep
  have hk := lifted D.scale hf
  rw [← h] at hk
  refine ⟨f,(D.classical hf).mpr ⟨?_,h ▸ he⟩,hr.same hk⟩
  rw [hrep.bracket_eq hrep,← hr.val.bracket_eq hr.val,hn]

end Realization


end Corner.Meridian
