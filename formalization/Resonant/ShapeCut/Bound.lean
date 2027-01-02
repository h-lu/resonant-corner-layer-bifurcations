module
public import Resonant.ShapeCut.Scale

@[expose] public noncomputable section
namespace Corner.ShapeCut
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

def factor (θ : Line) (j : ℕ) (i : Site K) (q : Box) :=
  θ (i.t * Real.exp q.2.1) * Real.exp q.2.1 ^ (j+1)

def trace (F : Profile) (θ : Line) (j : ℕ) (ρ h a : ℝ) (q : Box) :=
  θ (h*Real.exp q.2.1 / a) * (h*Real.exp q.2.1)^(j+1) *
    F (ρ*Real.exp q.1,q.2.2.2) q.2.2.1

lemma tame (ht : Cut θ 1) (j : ℕ) :
    Tame (fun _ : Site K => (0:Box)) (factor θ j) := by
  have hh : Tame (fun _ : Site K => (0:Box)) (fun i _ => i.t) :=
    Lens.bounded_const ⟨1,one_pos,fun i => by
      rw [Real.norm_of_nonneg i.lit.1]
      exact i.lit.2⟩
  exact ((hh.mul (Lens.at_zero contDiff_snd.fst.exp)).post ht.2.1).mul
    (Lens.at_zero (contDiff_snd.fst.exp.pow _))

lemma combine (hg : Growing I (j+2:ℕ) F) (ho : IsOpen I) (hk : K ⊆ I)
    (hc : IsCompact K) (ht : Cut θ 1) : ∃ C > 0, ∀ i : Site K, ∀ k ≤ j+1,
    ‖iteratedFDeriv ℝ k (fun q => factor θ j i q * centered F i (entry i q)) 0‖ ≤
      C*weight (j+2) i := by
  have hh := (weighted hg ho hk hc).comp (argument hc)
  exact Weave.up_to (hh.factor (tame ht j)) (j+1)

lemma bound (hg : Growing I (j+2:ℕ) F) (ho : IsOpen I) (hk : K ⊆ I)
    (hc : IsCompact K) (ht : Cut θ 1) : ∃ C > 0, ∀ ρ ∈ K, ∀ z x h a : ℝ,
    0 < h → h ≤ a → ∀ k ≤ j+1,
    ‖iteratedFDeriv ℝ k (trace F θ j ρ h a) (0,0,z,x)‖ ≤
      C*h^(j+1)*(1+|z|)^(j+2) := by
  obtain ⟨C,hC,hb⟩ := combine hg ho hk hc ht
  refine ⟨C,hC,fun ρ hr z x h a hh ha k hkj => ?_⟩
  have hp := hh.trans_le ha
  let i : Site K := ⟨ρ,hr,z,x,h/a,(div_pos hh hp).le,(div_le_one hp).mpr ha⟩
  have he : (fun q => trace F θ j ρ h a (q+(0,0,z,x))) =
      h^(j+1) • (fun q => factor θ j i q * centered F i (entry i q)) := by
    ext q
    simp only [factor,i,trace,centered,ShapeODE.joint,entry,origin,Prod.fst_add,Prod.snd_add,
      add_zero,Pi.smul_apply,smul_eq_mul,mul_pow,div_mul_eq_mul_div]
    ring
  have ht₁ : ContDiffAt ℝ ∞ (fun q => factor θ j i q * centered F i (entry i q)) 0 :=
    ((tame ht j).smooth i).mul (((weighted hg ho hk hc).comp (argument hc)).smooth i)
  have hm := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := trace F θ j ρ h a) k
    ((0,0,z,x):Box) 0
  rw [zero_add,he,iteratedFDeriv_const_smul_apply (ht₁.of_le (by simp))] at hm
  rw [← hm,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ h^(j+1)),mul_comm C,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i k hkj) (by positivity)

end Corner.ShapeCut
