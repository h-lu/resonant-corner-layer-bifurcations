module
public import Resonant.RankOne.Perturb
public import Resonant.Directional.Fields
public import Corner.Separation

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {d : Data N} {U F : Family N} {χ : RealChart N}
  {φ ψ g : Field N} {u v w : X B} {i : ℕ} {h H a b δ r t x y μ L A₀ T p K β : ℝ}


/-- Only the mean and domain enter the spectral problem. The original gap
function continues to supply the geometric background to the resolvent. -/
abbrev alter (B : Base N) {g : Field N} (hg : Smooth B.d.closed g) : Base N :=
  ⟨⟨B.d.Ω,g,B.d.q,B.d.r₀⟩,B.ok.1,B.ok.2.1,hg,B.ok.2.2.2⟩

variable (hg : Smooth B.d.closed g)
include hg

lemma pair_alter : pair (alter B hg) = pair B := by
  ext u v
  exact (pair_field (B := alter B hg) u v).trans (pair_field (B := B) u v).symm

lemma smooth_alter (u : X B) (hf : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 φ x)
    (he : Realizes B φ u) : S (alter B hg) u = S B u := by
  obtain ⟨f,hf',hrep,h⟩ := S_classical B hf u he
  rw [S_original (alter B hg) (f := f) hf' u h]
  exact ContinuousMap.ext hrep

/-- Compare the responses to a continuous source by testing their difference
against itself. This difference already has a C¹ representative. -/
lemma S_alter : S (alter B hg) = S B := by
  apply ContinuousLinearMap.ext
  intro u
  change X B at u
  let A : X B →L[ℝ] X B := S (alter B hg)
  let z : X B := A u - S B u
  have hz : S (alter B hg) z = S B z :=
    smooth_alter hg z (φ := smoothRep (B := alter B hg) u - smoothRep (B := B) u)
      (fun _ _ => ((rep_smooth (B := alter B hg) u).sub (rep_smooth (B := B) u)).contDiffAt)
      (fun _ => rfl)
  have hv : pair B z z = 0 := by
    have he := S_symmetric (B := alter B hg) u z
    rw [pair_alter hg,hz] at he
    change pair B (A u) z = pair B u (S B z) at he
    change pair B (A u - S B u) z = 0
    rw [map_sub (pair B) (A u) (S B u),sub_apply,he,S_symmetric (B := B),sub_self]
  rw [pair_self,sq_eq_zero_iff,norm_eq_zero] at hv
  exact sub_eq_zero.mp (emb_inj B (hv.trans (map_zero _).symm))

lemma right_alter (h b : ℝ) (u v : X B) :
    right (B := alter B hg) h u b v = right (B := B) h u b v := by
  unfold right RankOne.green RankOne.shift multiplier remove proj
  rw [S_alter hg,pair_alter hg]
  rfl
end Corner.Directional
