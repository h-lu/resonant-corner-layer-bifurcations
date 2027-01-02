module
public import Resonant.Centers.Data

@[expose] public noncomputable section
namespace Corner.Centers
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}


lemma side_values (ha : 0 < v.a) (hx : 0 < reference v.a M.ρ n m)
    (hη : η ∈ Ioo (0:ℝ) 1) :
    let x := reference v.a M.ρ n m
    energy v M n m ((1-η)*x) ∈ Icc (-(3*η*v.a)) (-(η*v.a)) ∧
    energy v M n m ((1+η)*x) ∈ Icc (η*v.a) (3*η*v.a) := by
  dsimp only
  rw [ref_energy ha hx,ref_energy ha hx]
  have h := hη.1
  have h' := hη.2
  have hu := mul_le_mul_of_nonneg_right (show η^2 ≤ η by nlinarith) ha.le
  have ht := mul_nonneg h.le ha.le
  have hs := mul_nonneg (sq_nonneg η) ha.le
  constructor <;> constructor <;> nlinarith

lemma Control.around (H : Control v M L ε r B) (ha : 0 < v.a)
    (hm : admissible M m) (hη : η ∈ Ioo (0:ℝ) 1) (he : 3*η*v.a < r/2)
    (hx : reference v.a M.ρ n m ∈ Ioo 0 (min ε (η*v.a/B)/2)) :
    let x := reference v.a M.ρ n m
    ∀ s, Passage (fun h => L h n m s) ((1-η)*x) ((1+η)*x) ε := by
  let x := reference v.a M.ρ n m
  have hx' : 0 < x := hx.1
  have hB := H.cost
  have h₁ := hη.1
  have h₂ := hη.2
  have hu : 2*x < min ε (η*v.a/B) := (lt_div_iff₀' (by norm_num : (0:ℝ)<2)).mp hx.2
  have hh := lt_min_iff.mp hu
  have hl : (1-η)*x ∈ Ioo 0 ε := ⟨mul_pos (sub_pos.mpr h₂) hx',by nlinarith [hh.1]⟩
  have hr : (1+η)*x ∈ Ioo 0 ε := ⟨by positivity,by nlinarith [hh.1]⟩
  have hlr : (1-η)*x < (1+η)*x := by nlinarith
  have hd : B*((1+η)*x) < η*v.a :=
    (mul_lt_mul_of_pos_left (by nlinarith : (1+η)*x < 2*x) hB).trans ((lt_div_iff₀' hB).mp hh.2)
  have hd' := (mul_lt_mul_of_pos_left hlr hB).trans hd
  have ht := mul_pos h₁ ha
  obtain ⟨⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩ := side_values ha hx' hη
  dsimp only
  intro s
  have hu₁ := abs_le.mp (H.close n m hm _ hl (abs_le.mpr ⟨by linarith,by linarith⟩) s)
  have hu₂ := abs_le.mp (H.close n m hm _ hr (abs_le.mpr ⟨by linarith,by linarith⟩) s)
  refine passes (H.rises n m hm s) H.width hl hr hlr (abs_lt.mpr ⟨?_,?_⟩)
    (abs_lt.mpr ⟨?_,?_⟩) ?_ ?_ <;> linarith

lemma Control.locate (H : Control v M L ε r B) (ha : 0 < v.a)
    (hρ : 0 < M.ρ) (hδ : 0 < δ) :
    ∃ η ≤ δ, ∃ j : ℕ, ∀ n m : ℕ, j ≤ n+m → admissible M m →
      let x := reference v.a M.ρ n m
      0 < x ∧ ∀ s, Passage (fun h => L h n m s) ((1-η)*x) ((1+η)*x) ε := by
  obtain ⟨η,hη,he,hr⟩ := distance_small ha H.width hδ
  have := hη.1
  have := H.cost
  have := H.interval
  obtain ⟨j,hj⟩ := ref_small ha hρ (show 0 < min ε (η*v.a/B)/2 by positivity)
  exact ⟨η,he,j,fun n m hnm hm =>
    ⟨(hj n m hnm).1,H.around ha hm hη hr (hj n m hnm)⟩⟩


end Corner.Centers
