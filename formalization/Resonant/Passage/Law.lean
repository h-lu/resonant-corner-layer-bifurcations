module
public import Resonant.Passage.Count

@[expose] public noncomputable section
namespace Corner.Passage
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}


lemma conditions (ha : 0 < v.a) (hm : ModelSmooth M) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h*M.ρ ≤ 1 ∧ |h * avg (betaZero v M)| ≤ v.a/8 ∧
      h * gap v M ≤ c ∧ 8 * (C*h^2) ≤ h * gap v M ∧ 8 * h^3 < h * gap v M := by
  have hh : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hp := pos_gap ha hm.1
  have h₁ := hh.mul_const M.ρ
  have h₂ := (hh.mul_const (avg (betaZero v M))).abs
  have h₃ := hh.mul_const (gap v M)
  have h₄ := (hh.pow 2).const_mul 8
  rw [zero_mul] at h₁ h₂ h₃
  rw [abs_zero] at h₂
  norm_num at h₄
  filter_upwards [h₁.eventually (ge_mem_nhds zero_lt_one),
    h₂.eventually (ge_mem_nhds (by positivity : 0 < v.a/8)),
    h₃.eventually (ge_mem_nhds hc),small_square hp (8*C),h₄.eventually (gt_mem_nhds hp),
    self_mem_nhdsWithin] with h hi hj hk he hu hx
  change 8*h^2 < gap v M at hu
  refine ⟨hi,hj,hk,by linarith only [he],?_⟩
  linarith only [mul_lt_mul_of_pos_left hu (show 0 < h from hx)]

lemma fine (hv : Calibrated v) (hm : ModelSmooth M) (hf : M.toroidal = false)
    (hl : Enumerates v M L) (hb : Band.Tube v M) (hs : S.L.potential = v.lower)
    (hq : Quasi v M S) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Fine v M L c C h := by
  obtain ⟨b,hb,C,hC,he⟩ := sharp hv hm hf hl hb hs hq
  have ha := hv.2.2.2.2.1
  let c := min (b/4) (v.a/8)
  have hc : 0 < c := by unfold c; positivity
  have hu : 4*c ≤ b := by linarith only [show c ≤ b/4 from min_le_left ..]
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [he,hl,Strip.valid hm,conditions ha hm hc C]
    with h hx hr hd ⟨h₀,h₁,h₂,h₃,h₄⟩
  refine ⟨hd,ha,hf,hr,?_,min_le_right ..,h₀,h₁,h₂,h₃,h₄⟩
  intro n m hn
  apply hx
  refine ⟨hn.1,hn.2.imp (fun h => h.trans hu) ?_⟩
  rintro ⟨σ,hσ⟩
  exact ⟨σ,hσ.trans hu⟩

theorem law (hv : Calibrated v) (hm : ModelSmooth M) (hf : M.toroidal = false)
    (hl : Enumerates v M L) (hb : Band.Tube v M) (hs : S.L.potential = v.lower)
    (hq : Quasi v M S) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), LevelLaw v M L c C h := by
  obtain ⟨c,hc,C,hC,hu⟩ := fine hv hm hf hl hb hs hq
  exact ⟨c,hc,C,hC,hu.mono fun _ H => H.law hv⟩


end Corner.Passage
