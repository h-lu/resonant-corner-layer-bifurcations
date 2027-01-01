module
public import Resonant.Plumb.Weights

@[expose] public noncomputable section
namespace Corner.Verge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace Plumb Physical
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}
variable {z n₀ : E N} {D₀ : Set (E N)}


abbrev Distant (M : Setup N) := {p : Probe M // OuterPath.Far M p.spot}

lemma distance_gap (M : Setup N) (hd : d ∈ M.P.S) (hx : y ∈ d.closed \ d.strip) :
    y ∈ M.distant d := by
  have hs : 8*M.r < d.r₀ := (M.fits _ hd).small
  exact ⟨hx.1,(show M.r ≤ d.r₀ by linarith [M.pos]).trans (far_lower (M.P.compact.1 _ hd) hx)⟩

lemma edge_far (M : Setup N) (hd : d ∈ M.P.S) (hx : y ∈ rim d M.r) :
    y ∈ M.distant d := by
  have hs : 8*M.r < d.r₀ := (M.fits _ hd).small
  have he := (M.fits _ hd).separate (x := y)
    (hx.2.trans (show M.r ≤ 2*M.r by linarith [M.pos]))
  exact ⟨hx.1,(show M.r ≤ d.r₀ by linarith [M.pos]).trans he.le⟩

lemma gradient_bound (M : Setup N) :
    ∃ C > 0, ∀ d ∈ M.P.S, ∀ y ∈ M.distant d, ‖fderiv ℝ (rate d) y‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := ((mass_stable M).diff.bound
    (b := fun p : Distant M => p.val.spot) fun p => p.property).value
  refine ⟨C,hC,fun d hd y hy => ?_⟩
  let a : Site N := ⟨d,M.P.compact.1 _ hd⟩
  let p : Spot M.P := ⟨still a,hd,.inr rfl,0,by simp,y,hy.1⟩
  have he : Label d ∅ := by simp [Label]
  exact hc ⟨⟨p,∅,he,1,one_pos,le_rfl⟩,hy⟩

lemma rate_lip (M : Setup N) :
    ∃ C > 0, ∀ d ∈ M.P.S, ∀ z ∈ frontier d.Ω, ∀ n, Outward d.Ω z n → ∀ s ∈ Set.Ico 0 M.r,
      |rate d (z-s • n) - rate d z| ≤ C*s := by
  obtain ⟨C,hC,hc⟩ := gradient_bound M
  refine ⟨C,hC,fun d hd z hz n hn s hs => ?_⟩
  have hg := M.P.compact.1 d hd
  have he := (M.fits d hd).ray_segment hg hz hn hs
  have hd' : segment ℝ z (z-s • n) ⊆ M.distant d := fun _ hx => edge_far M hd (he hx)
  have hh := (convex_segment z (z-s • n) (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun _ hx => ((rate_pos hg).1 _ (M.off d (hd' hx))).differentiableAt (by simp))
    (fun _ hx => hc _ hd _ (hd' hx)) (left_mem_segment ..) (right_mem_segment ..)
  rwa [Real.norm_eq_abs,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
    Real.norm_of_nonneg hs.1,normal_length hg hz hn,mul_one] at hh

end Corner.Verge
