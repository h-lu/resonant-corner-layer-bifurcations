module
public import Resonant.Meridian.Diagonal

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


def tests (A : Weight) : Submodule ℂ (graph A) where
  carrier := {u | ∃ f, rapidWave f ∧ Rep (J A u) f}
  add_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨_,add_rapid hf hg,by rw [map_add]; exact hu.add hv⟩
  zero_mem' := ⟨_,zero_rapid,by rw [map_zero]; exact Rep.zero⟩
  smul_mem' := by
    rintro s u ⟨f,hf,hu⟩
    exact ⟨_,smul_rapid hf s,by rw [map_smul]; exact hu.smul _⟩

lemma tests_eq (S : Scale) {v₀ : graph S.A} (h : v₀ ∈ tests S.A) : ∃ f, ∃ hf : rapidWave f, v₀ = lift S hf := by
  obtain ⟨f,hf,hv⟩ := h
  exact ⟨f,hf,J_injective S.L S.A hv.val⟩

lemma tests_dense (S : Scale) : (tests S.A).topologicalClosure = ⊤ := by
  have hb : (tests S.A)ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    rw [Submodule.mem_bot]
    apply mode_total S
    intro q
    exact (Submodule.mem_orthogonal _ _).mp hu _ ⟨_,test S.L q,vector_rep S.L q⟩
  rw [← Submodule.orthogonal_orthogonal_eq_closure,hb]
  simp

lemma approximate (S : Scale) (u : graph S.A) (hε : 0 < ε) :
    ∃ f, ∃ hf : rapidWave f, ‖u - lift S hf‖ < ε := by
  have hu : u ∈ closure (tests S.A : Set (graph S.A)) := by
    rw [← Submodule.topologicalClosure_coe,tests_dense]
    exact Submodule.mem_top
  obtain ⟨v,hv,h⟩ := Metric.mem_closure_iff.mp hu ε hε
  obtain ⟨f,hf,rfl⟩ := tests_eq S hv
  exact ⟨_,hf,by rwa [← dist_eq_norm]⟩

theorem density (S : Scale) (h : WaveDomain U) (hε : 0 < ε) :
    ∃ f, rapidWave f ∧ jetDistSq U (waveJet f) < ε^2 := by
  have hp := positive
  obtain ⟨f,hf,hd⟩ := approximate S (realize S h) (show 0 < Real.sqrt (period * ε^2) by positivity)
  refine ⟨f,hf,lt_of_mul_lt_mul_left ?_ hp.le⟩
  have hh := pow_lt_pow_left₀ hd (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [Real.sq_sqrt (by positivity)] at hh
  exact (lower_jet (S := S) (represent S h) (lifted S hf)).trans_lt hh


end Corner.Meridian
