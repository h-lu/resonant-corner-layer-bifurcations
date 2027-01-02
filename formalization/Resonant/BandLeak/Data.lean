module
public import Resonant.PacketBand.Iteration

@[expose] public noncomputable section
namespace Corner.BandLeak
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real
open PacketTrace (coeff normSq mode)
open PacketBand (test osc principal Amp Phase Regular Divide packet Separates)
variable {J : Set (E N)} {K : Set (E m)} {ξ₀ η₀ : E m}
  {amp S : E m × E N → ℝ} {den : PacketBand.Args (E m) N → ℝ}

structure Bundle (B : Sheet N) (ρ : Field N) (m : ℕ) where
  J : Set (E N)
  a : E m × E N → ℝ
  phase : E m × E N → ℝ
  closed : IsClosed J
  amp_reg : ∀ p y, y ∈ B.D → ContDiffAt ℝ ∞ a (p,y)
  phase_reg : ∀ p y, y ∈ B.D → ContDiffAt ℝ ∞ phase (p,y)
  supported : ∀ p y, y ∉ J → a (p,y) = 0
  inner : ∀ p : E m, ‖p‖ ≤ 1/2 → ∀ y ∈ B.D ∩ J,
    principal B.d ρ (fun y => phase (p,y)) y ≤ 1/2
  shell : ∀ p ∈ WavePhase.shell m, ∀ y ∈ B.D ∩ J,
    principal B.d ρ (fun y => phase (p,y)) y = ‖p‖^2
  outer : ∀ p : E m, ‖p‖ ∈ Icc (2:ℝ) 4 → ∀ y ∈ B.D ∩ J,
    2 ≤ principal B.d ρ (fun y => phase (p,y)) y
  linear : ∀ p : E m, 4 ≤ ‖p‖ → ∀ y ∈ B.D,
    a ((4/‖p‖) • p,y) = a (p,y) ∧
    phase ((4/‖p‖) • p,y) = 4/‖p‖ * phase (p,y)

def cut (A : SurfaceSpec.Expansion s) (h : ℝ) :=
  (A.finite (bddAbove_Iic (a := 1/h^2))).toFinset

lemma in_cut (A : SurfaceSpec.Expansion s) (hh : 0 < h) (i : ℕ) :
    i ∈ cut A h ↔ h^2*A.val i ≤ 1 := by
  rw [cut,Set.Finite.mem_toFinset,mem_preimage,mem_Iic,le_div_iff₀ (sq_pos_of_pos hh),mul_comm]

lemma card_cut (A : SurfaceSpec.Expansion s) (h : ℝ) :
    (cut A h).card = WeightRank.count A h := by
  rw [cut,WeightRank.count,Set.ncard_eq_toFinset_card _ (A.finite bddAbove_Iic)]

namespace Bundle
variable (L : Bundle B ρ m)

def symbol (z : E m × E N) := principal B.d ρ (fun y => L.phase (z.1,y)) z.2
def lift (b : PacketBand.Args (E m) N) := L.a (b.1.1,b.2)
def wave (p : E m) (h θ : ℝ) := test (fun y => L.a (p,y)) (fun y => L.phase (p,y)) h θ

lemma reg (K : Set (E m)) : Phase B K L.phase := fun _ hz => L.phase_reg _ _ hz.2

lemma good (K : Set (E m)) : Amp B K L.J L.lift :=
  ⟨fun b hb => (L.amp_reg _ _ hb.2).comp (f := fun z : PacketBand.Args (E m) N =>
    (z.1.1,z.2)) b (contDiffAt_fst.fst.prodMk contDiffAt_snd),
    fun z _ hy => L.supported z.1 _ hy⟩

lemma sym_reg (s : DataSet B 1 0 ρ) (p : E m) (hy : y ∈ B.D) :
    ContDiffAt ℝ ∞ L.symbol (p,y) :=
  ((PacketBand.param_grad (Surface.normal_smooth B.hd (B.label.1 hy))
    (L.phase_reg p y hy)).norm_sq ℝ).div ((s.reg _ hy).comp (p,y) contDiffAt_snd)
      (s.weight _ hy).ne'

lemma wave_smooth (p : E m) (h θ : ℝ) : Smooth B.D (L.wave p h θ) :=
  (L.good univ).reg.smooth (L.reg univ) (mem_univ p) (t := 0) ⟨le_rfl,zero_le_one⟩ h θ

end Bundle

end Corner.BandLeak
