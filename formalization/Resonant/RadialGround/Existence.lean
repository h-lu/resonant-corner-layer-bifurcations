module
public import Resonant.RadialGround.Sign

@[expose] public noncomputable section
namespace Corner.RadialGround
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}

structure Ground (N : ℕ) (h L : ℝ) (V : Line) (μ : ℝ) (f : Line) : Prop
    extends UnitState N h L V μ f where
  pos : ∀ r ∈ band, 0 < f r

lemma flip (hf : UnitState N h L V₀ μ f) : UnitState N h L V₀ μ ((-1:ℝ) • f) := by
  refine ⟨hf.toChannel.smul _,?_⟩
  rw [smul_mul_assoc,mul_smul_comm,rad_smul,rad_smul,hf.unit]
  norm_num

lemma Spectrum.ground (S : Spectrum N h L V₀)
    (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band) :
    ∃ f, Ground N h L V₀ S.bottom f := by
  obtain ⟨f,hf⟩ := S.state
  obtain ⟨a,ha⟩ := S.abs_multiple hN hh hc hf
  have h₀ := left_ne hf hh hc
  have h := ha (1/2) (by norm_num [band])
  rcases lt_or_gt_of_ne h₀ with h₁|h₁
  · rw [abs_of_neg h₁] at h
    have he : a = -1 := mul_right_cancel₀ h₀ (h.symm.trans (neg_one_mul _).symm)
    refine ⟨_,flip hf,positive (flip hf) hh hc ?_⟩
    intro r hr
    rw [Pi.smul_apply,smul_eq_mul,← he,← ha r hr]
    apply abs_nonneg
  · rw [abs_of_pos h₁] at h
    have he : a = 1 := mul_right_cancel₀ h₀ (h.symm.trans (one_mul _).symm)
    refine ⟨_,hf,positive hf hh hc ?_⟩
    intro r hr
    have h := ha r hr
    rw [he,one_mul] at h
    exact abs_eq_self.mp h

theorem exists_ground (hN : 3 ≤ N) (hh : 0 < h) (hV : radialPotential F h V₀)
    (hc : ContinuousOn V₀ band) (hF : ClassicalField (shell N) F) (l : ℕ) :
    ∃ μ f, Ground N h (h^2*eigen N l) V₀ μ f := by
  obtain ⟨S⟩ := exists_spectrum hN hh hV hc hF l
  exact ⟨S.bottom,S.ground (by omega) hh hc⟩

lemma Ground.lowest (hf : Ground N h (h^2*eigen N l) V₀ μ f) (hN : 2 ≤ N)
    (hh : 0 < h) (hV : radialPotential (R h) h V₀) (hc : ContinuousOn V₀ band)
    (hY : Zonal N l Y) : LowestRadial R h Y (angularLift f Y) := by
  apply ShellRadial.lowest hN hh hV hc hf.toUnitState hf.pos ⟨hY.1,hY.2.1,hY.2.2.1⟩
  simpa only [Angular.br,avg,Pi.mul_apply,sq] using hY.2.2.2.2.1

lemma Ground.minimal (hf : Ground N h L V₀ μ f) (hN : 2 ≤ N) (hh : 0 < h)
    (hc : ContinuousOn V₀ band) (hg : UnitState N h L V₀ ν g) : μ ≤ ν := by
  have h := hf.lower hf.pos hN hh hc hg.toProfile
  rwa [hg.unit,mul_one,hg.energy_eq] at h


end Corner.RadialGround
