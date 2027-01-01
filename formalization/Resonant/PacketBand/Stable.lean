module
public import Resonant.PacketBand.Jets

@[expose] public noncomputable section
namespace Corner.PacketBand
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
variable {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] {P : Set X₀}
  {J : Set (E N)} {a₀ b₀ : (X₀ × ℝ) × E N → ℝ} {S : X₀ × E N → ℝ} {z₀ : X₀}

lemma param_lap {a : X₀ × E N → ℝ} {b : X₀ × E N}
    (hn : ContDiffAt ℝ ∞ d.normal b.2) (ha : ContDiffAt ℝ ∞ a b) :
    ContDiffAt ℝ ∞ (fun z : X₀ × E N => surfaceLap d (fun y => a (z.1,y)) z.2) b := by
  apply ContDiffAt.sum
  intro i _
  exact param_cov hn ha 2 (u := fun _ _ => EuclideanSpace.single i 1) contDiffAt_const

lemma local_zero (d : Data N) (hf : f =ᶠ[𝓝 y] 0) :
    f y = 0 ∧ grad d f y = 0 ∧ surfaceLap d f y = 0 := by
  refine ⟨hf.eq_of_nhds,?_,?_⟩
  · apply ext_inner_right ℝ
    intro v
    rw [grad,tang_inner,hf.fderiv_eq,inner_zero_left]
    simp
  apply Finset.sum_eq_zero
  intro i _
  rw [Zoom.cov_congr d hf]
  simp [cov]

def step₁ (B : Sheet N) (ρ : Field N) (a : Args X₀ N → ℝ) (S : X₀ × E N → ℝ)
    (b : Args X₀ N) := first B.d ρ (fun y => a (b.1,y)) (fun y => S (b.1.1,y)) b.2

def step₂ (B : Sheet N) (ρ : Field N) (a : Args X₀ N → ℝ)
    (b : Args X₀ N) := second B.d ρ (fun y => a (b.1,y)) b.2

lemma Amp.stable (ha : Amp B P J a₀) (hs : Phase B P S) (hj : IsClosed J)
    (s : DataSet B 1 0 ρ) :
    Amp B P J (step₁ B ρ a₀ S) ∧ Amp B P J (step₂ B ρ a₀) := by
  have hr (b : Args X₀ N) (hb : b ∈ (P ×ˢ Icc (0:ℝ) 1) ×ˢ B.D) :
      ContDiffAt ℝ ∞ (step₁ B ρ a₀ S) b ∧ ContDiffAt ℝ ∞ (step₂ B ρ a₀) b := by
    have hn := Surface.normal_smooth B.hd (B.label.1 hb.2)
    have hw : ContDiffAt ℝ ∞ (fun z : Args X₀ N => ρ z.2) b :=
      (s.reg _ hb.2).comp b contDiffAt_snd
    have hg : ContDiffAt ℝ ∞ (fun z : Args X₀ N => S (z.1.1,z.2)) b :=
      (hs _ ⟨hb.1.1,hb.2⟩).comp b (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hu := ha.reg b hb
    have hp := (s.weight _ hb.2).ne'
    exact ⟨((hu.mul (param_lap hn hg)).add (contDiffAt_const.mul
      ((param_grad hn hu).inner ℝ (param_grad hn hg)))).div hw hp,
      (param_lap hn hu).div hw hp⟩
  have hz (z : Param X₀) (y : E N) (hy : y ∉ J) :
      step₁ B ρ a₀ S (z,y) = 0 ∧ step₂ B ρ a₀ (z,y) = 0 := by
    obtain ⟨h₀,h₁,h₂⟩ := local_zero B.d (f := fun x => a₀ (z,x)) (y := y)
      ((hj.isOpen_compl.eventually_mem hy).mono fun x hx => ha.support z x hx)
    simp [step₁,step₂,first,second,h₀,h₁,h₂]
  exact ⟨⟨fun _ hb => (hr _ hb).1,fun _ _ hy => (hz _ _ hy).1⟩,
    ⟨fun _ hb => (hr _ hb).2,fun _ _ hy => (hz _ _ hy).2⟩⟩

end Corner.PacketBand
