module
public import Resonant.ShellPerturb.Sign
public import Resonant.Crossing.Ordered

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}
open Shell ShellInvariant ShellLevels RadialGround SeedEstimate
variable {χ η f g : Line} {I : ℝ} {D : Built v (0 : Field N) R} {H : Built v (seed N k I χ) U}
  {hd : Geometry ((shell N).mean p)} {hN : 2 ≤ N}
open Angular Harmonic ShellRadial
variable {S : System N h (R h) f δ} {Y W : Field N}
variable {γ ρ τ ξ β : ℝ}

variable {L K : ℝ} {τ₀ : ℕ → ℝ → ℝ} {H₀ : ℕ → ℝ}


def Hit (p : Field N) (U R : Family N) (k l : ℕ) (h L c : ℝ) :=
  let d := (shell N).mean p
  Inertia d h (U h) (offset N l) 1 ∧
    (∀ b, Level d h (U h) b → b ≠ 0 → c*h^(k+3) ≤ |b|) ∧
    ∃ ψ Y z, Mode d h (U h) 0 ψ ∧ Zonal N l Y ∧ LowestRadial R h Y z ∧
      (∃ b ≤ (1:ℝ), Mode (shell N) h (R h) b z) ∧ norm₂ (shell N) (ψ-z) ≤ L*h^k

lemma BlockAt.hit (P₀ : BlockAt S p U k l C r (L*h^k) (c*h^(k+3)))
    (A : Resolution (meanBase hd) h (U h)) (hv : Axial (Z ((shell N).mean p) U h))
    (hz : A.val (offset N l) = 0) :
    Hit p U R k l h (2*L) (c/16) := by
  have hy := zonal S.dimension l
  have hg := (P₀.isolate A hy).1
  obtain ⟨ψ,hψ,he⟩ := P₀.vector A hy hv
  rw [hz] at hψ
  have hu := (S.ground l).lowest S.dim S.pos S.pot S.cont hy
  refine ⟨hg.inertia (div_pos P₀.window.positive (by norm_num)) hz,fun b hb hn => ?_,
    ψ,_,_,hψ,hy,hu,⟨S.val l,by linarith [P₀.loc.low,P₀.window.radius],(zonal_unit hy).mode S⟩,?_⟩
  · have hh := hg.gap hb (by rwa [hz])
    rw [hz,sub_zero,div_mul_eq_mul_div] at *
    exact hh
  rw [mul_assoc]
  exact he

def Crosses (v : Normal) (p : Field N) (U R : Family N) (k : ℕ)
    (τ₀ : ℕ → ℝ → ℝ) (d M L c : ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ l, Zone v N l d h →
    |τ₀ l h - (h^2*eigen N l-v.a)| ≤ M*h^2 ∧
    (τ₀ l h = 0 → Hit p U R k l h L c)

lemma crosses (h₃ : 3 ≤ N) (hv : Calibrated v) (hk : SeedOK v N k I χ)
    (H : Built v (seed N k I χ) U) (D : Built v (0 : Field N) R) :
    ∃ d > 0, ∃ M > 0, ∃ L > 0, ∃ c > 0, ∃ ε > 0, ∃ τ₀ : ℕ → ℝ → ℝ,
      (∀ l, ContinuousOn (τ₀ l) (Ioo 0 ε)) ∧ Crosses v (seed N k I χ) U R k τ₀ d M L c := by
  have hd := seed_geometry (by omega) hk
  obtain ⟨δ,hδ,M,hM,L,hL,c,hc,he⟩ := uniform h₃ hv hk H D
  let B := meanBase hd
  obtain ⟨ε,hε,ht⟩ := Crossing.interval B (H.reference hv hd).1
  refine ⟨_,width_pos hv.2.2.2.2.1 hδ,M+1,by positivity,2*L,by positivity,c/16,by positivity,
    ε,hε,fun l => Crossing.level B U (offset N l),fun _ => (ht.locally _).continuousOn,?_⟩
  filter_upwards [he,axial H,RefBuild.small,Ioo_mem_nhdsGT hε] with h he hv hh hi l hl
  obtain ⟨S,hS⟩ := he
  obtain ⟨h₁,C,r,P₀⟩ := hS l hl
  let A := (ht h hi).spectrum
  have ht' : Crossing.level B U (offset N l) h = A.val (offset N l) := (ht h hi).level _
  rw [ht']
  refine ⟨(abs_sub_le _ (S.val l) _).trans ?_,P₀.hit A hv⟩
  have hpow := pow_le_pow_of_le_one hh.1.le hh.2.le (show 2 ≤ 3 by decide)
  linarith only [P₀.coarse A,h₁,hpow]


end Corner.ShellPerturb
