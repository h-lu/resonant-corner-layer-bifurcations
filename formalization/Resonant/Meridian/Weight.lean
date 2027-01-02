module
public import Resonant.Meridian.Completeness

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


abbrev Weight := Tangential.LineForm.Weight

structure Scale where
  L : Ladder
  A : Weight
  d : ℝ
  shift : Energy.Shift L.potential A d

lemma scale (hF : Matched F) : ∃ S : Scale, S.L.potential = F := by
  obtain ⟨L,hL⟩ := ladder hF
  obtain ⟨A,d,hd⟩ := Energy.shift L.valid
  exact ⟨⟨L,A,d,hd⟩,hL⟩

def times (A : Weight) (f : Wave) : Wave := fun z x => (A z:ℂ)*f z x

def linked (A : Weight) (y w₀ : H) :=
  ∀ᵐ p ∂meridianMeasure, w₀ p = (A p.1:ℂ)*y p

variable {A : Weight} {w₁ : H}

lemma link (hf : Rep y f) (hg : Rep w₀ (times A f)) : linked A y w₀ := by
  filter_upwards [hf,hg] with p ha hb
  rw [ha,hb]
  rfl

lemma linked.rep (k : linked A y w₀) (hf : Rep y f) : Rep w₀ (times A f) := by
  filter_upwards [k,hf] with p ha hb
  rw [ha,hb]
  rfl

@[simp] lemma times_zero (A : Weight) : times A 0 = 0 := by
  ext z x
  simp [times]

lemma linked.zero (A : Weight) : linked A 0 0 := link Rep.zero (by rw [times_zero]; exact Rep.zero)

lemma linked.add (k : linked A y w₀) (k' : linked A y' w₁) :
    linked A (y+y') (w₀+w₁) := by
  filter_upwards [k,k',Lp.coeFn_add w₀ w₁,Lp.coeFn_add y y'] with p h₁ h₂ h₃ h₄
  rw [h₃,h₄,Pi.add_apply,Pi.add_apply,h₁,h₂,mul_add]

lemma linked.smul (k : linked A y w₀) (s : ℂ) : linked A (s • y) (s • w₀) := by
  filter_upwards [k,Lp.coeFn_smul s w₀,Lp.coeFn_smul s y] with p h₁ h₂ h₃
  rw [h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₁,smul_eq_mul,smul_eq_mul,mul_left_comm]

lemma linked.limit {Y B : ℕ → H} (k : ∀ n, linked A (Y n) (B n))
    (hY : Tendsto Y atTop (𝓝 y)) (hB : Tendsto B atTop (𝓝 w₀)) : linked A y w₀ := by
  obtain ⟨σ,hσ,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp hY).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hB.comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [h₁,h₂,ae_all_iff.mpr k] with p h₃ h₄ h₅
  apply tendsto_nhds_unique h₄
  refine ((h₃.comp hτ.tendsto_atTop).const_mul (A p.1:ℂ)).congr ?_
  exact fun n => (h₅ (σ (τ n))).symm


end Corner.Meridian
