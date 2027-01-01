module
public import Resonant.ShapeMatch.Unique

@[expose] public noncomputable section
namespace Corner.ShapeTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut ShapeSum
variable {k J : ℕ} {q : ShapeCut.Box}

lemma restrict_wide (j : ℕ) (hC : 0 < C) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 8*Rlog h →
      C*h^(j+1)*(1+|z|)^(j+2) ≤ (1/2:ℝ)^(j+1)*h^(half j) := by
  filter_upwards [ShapeCut.restrict j (show 0 < C*4^(j+2) by positivity),
    self_mem_nhdsWithin] with h he hh z hz
  have hp : 0 < h := hh
  have ha : 0 ≤ Rlog h := sq_nonneg _
  refine le_trans ?_ (he (2*Rlog h) (le_of_eq (abs_of_nonneg (by positivity))))
  have hb : 1+|z| ≤ 4*(1+|2*Rlog h|) := by linarith [le_abs_self (2*Rlog h)]
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb (j+2))
    (by positivity))
  rw [mul_pow]
  exact le_of_eq (by ring)

def Wide (K : Set ℝ) (θ : Line) (j : ℕ) (F : Profile) (a : ℝ) :=
  ∀ ρ ∈ K, ∀ h > (0:ℝ), ∀ z : ℝ, |z| ≤ 8*Rlog h → ∀ x, ∀ k ≤ j+1,
    ‖iteratedFDeriv ℝ k (trace F θ j ρ h a) (0,0,z,x)‖ ≤
      (1/2:ℝ)^(j+1)*h^(half j)

lemma shrink (hg : Growing I (j+2:ℕ) F) (ho : IsOpen I) (hk : K ⊆ I)
    (hc : IsCompact K) (ht : Cut θ 1) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), Wide K θ j F a := by
  obtain ⟨C,hC,hb⟩ := ShapeCut.bound hg ho hk hc ht
  obtain ⟨δ,hd,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (restrict_wide j hC)
  filter_upwards [Ioo_mem_nhdsGT hd] with a ha ρ hr h hp z hz x k hk'
  rcases le_or_gt h a with h'|h'
  · exact (hb _ hr _ _ _ _ hp h' k hk').trans (hh ⟨hp,h'.trans_lt ha.2⟩ z hz)
  rw [((outside ht ha.1 h' j ρ z x F).iteratedFDeriv ℝ k).eq_of_nhds]
  simp
  positivity

structure Selection (P : Revolution) (K : Set ℝ) (S : ℕ → Profile) (θ : Line)
    (α : ℕ → ℝ) : Prop extends Chosen P K S θ α where
  wide : ∀ j, Wide K θ j (ShapeCut.rad P (S (j+1))) (α j)

theorem select (hs : Profiles v P S) (hf : TorusFamily P) (hk : K ⊆ P.I)
    (hc : IsCompact K) : ∃ θ α, Selection P K S θ α := by
  obtain ⟨θ,ht⟩ := RefBuild.cut_exists one_pos
  have hh (j : ℕ) : Growing P.I (j+2:ℕ) (ShapeCut.rad P (S (j+1))) :=
    (ShapeCut.growth hf (hs.data (j+1))).mono (by omega)
  obtain ⟨α,hd,ha,hb⟩ := choose_width
    (D := fun j => Wide K θ j (ShapeCut.rad P (S (j+1)))) (fun j => shrink (hh j) hf.1 hk hc ht)
  refine ⟨θ,α,⟨ht,hd,ha,?_⟩,hb⟩
  intro j ρ hr h h' z hz
  exact hb j ρ hr h h' z (hz.trans (by linarith [show 0 ≤ Rlog h from sq_nonneg _]))

end Corner.ShapeTail
