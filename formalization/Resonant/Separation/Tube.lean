module
public import Resonant.Separation.Foot

@[expose] public noncomputable section
namespace Corner.Round
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
variable {N : ℕ} {o x y z : E N} {r t : ℝ} {Ω : Set (E N)}

variable {d : Data N} {a : ℝ}

lemma nonempty (hN : 2 ≤ N) (o : E N) (hr : 0 < r) :
    (Metric.sphere o r).Nonempty := by
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  exact NormedSpace.sphere_nonempty.mpr hr.le

lemma tube (hN : 2 ≤ N) (hs : d.surface = Metric.sphere o r)
    (hn : ∀ z ∈ d.surface, d.normal z = r⁻¹ • (z-o))
    (h₀ : 0 < d.r₀) (ha : d.r₀ < a) (hr : a < r)
    (hi : ∀ x : E N, |‖x-o‖-r| < a → x ∈ d.Ω ∧ (r < ‖x-o‖ ↔ 0 < d.q x)) :
    Tubular d := by
  have hp := (h₀.trans ha).trans hr
  refine ⟨h₀,a,ha,fun x => ‖x-o‖-r,foot o r,fun x hx => ?_,fun z hz t ht => ?_⟩
  · rw [hs] at hx
    have hb := (lower (nonempty hN o hp) x).trans_lt hx
    have hd : 0 < ‖x-o‖ := by linarith [(abs_lt.mp hb).1]
    have hu : ContDiffAt ℝ ∞ (fun y => ‖y-o‖) x :=
      (contDiffAt_id.sub contDiffAt_const).norm ℝ (norm_pos_iff.mp hd)
    have hf : foot o r x ∈ d.surface := hs.symm ▸ foot_mem hp hd
    obtain ⟨hΩ,hq⟩ := hi x hb
    refine ⟨hΩ,hu.sub contDiffAt_const,contDiffAt_const.add
      ((contDiffAt_const.div hu hd.ne').smul (contDiffAt_id.sub contDiffAt_const)),
      hf,?_,?_,?_,sub_pos.trans hq⟩
    · rw [Data.atR,hn _ hf]
      exact recover hp hd
    · rw [hs,distance hp hd]
    · intro z hz he
      rw [hs] at hz
      exact foot_unique hp hd hz he
  · rw [Data.atR,hn _ hz]
    exact coordinates hp (hs ▸ hz) (ht.trans hr)
end Corner.Round
