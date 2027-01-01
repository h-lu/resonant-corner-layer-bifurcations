module
public import Resonant.ShellPerturb.Fixed
public import Resonant.Locality.Cube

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

variable {e₀ : E N ≃ₗᵢ[ℝ] E N}


lemma orient (h₃ : 3 ≤ N) (hq : OnDegree l q) (hf : Harmonic.Fixed (pole N) q)
    (hy : Zonal N l Y) : ∃ s : ℝ, |s| = 1 ∧ s • q = Y := by
  have hn : q (pole N) ≠ 0 := by
    intro h
    have he := hf.vanish hq.solid (by omega) (pole_mem (by omega)) h
    have ht := hq.normalized
    rw [he,br_zero] at ht
    exact zero_ne_one ht
  have hh : ∃ s : ℝ, |s| = 1 ∧ 0 < s*q (pole N) := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨-1,by norm_num,by linarith⟩
    exact ⟨1,abs_one,by simpa⟩
  obtain ⟨s,hs,hp⟩ := hh
  have hu := hq.solid.smul s
  refine ⟨s,hs,zonal_unique h₃ ⟨hu.reg,hu.lap,hu.scale,hp,?_,hf.smul s⟩ hy⟩
  have hm : br (s • q) (s • q) = 1 := by
    rw [br_smul,br_smul',hq.normalized,mul_one,← sq,← _root_.sq_abs,hs,one_pow]
  simpa only [br,ShellPolar.avg,Pi.mul_apply,sq] using hm

lemma distance_sign (d : Data N) (ψ q : Field N) (f : Line) (hs : |s| = 1) :
    norm₂ d ((s • ψ) - angularLift f (s • q)) = norm₂ d (ψ-angularLift f q) := by
  have hh : s^2 = 1 := by rw [← _root_.sq_abs,hs,one_pow]
  rw [norm₂,norm₂,Pairing,Pairing]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have he : ((s • ψ)-angularLift f (s • q)) x = s*(ψ-angularLift f q) x := by
    simp only [Pi.sub_apply,angularLift,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,mul_mul_mul_comm,← sq,hh,one_mul]

lemma BlockAt.vector (P₀ : BlockAt S p U k l C r ε γ)
    (A : Resolution (meanBase hd) h (U h)) (hy : Zonal N l Y)
    (hv : Axial (Z ((shell N).mean p) U h)) :
    ∃ ψ, Mode ((shell N).mean p) h (U h) (A.val (offset N l)) ψ ∧
      norm₂ (shell N) (ψ-angularLift (S.state l) Y) ≤ 2*ε := by
  obtain ⟨hi,hm,_⟩ := P₀.isolate A hy
  have hc := hi.single (div_pos P₀.window.positive (by norm_num))
  have hu := A.mode (offset N l)
  have hψ := invariant S.dim A hc hu hv hy (S.ground l).cont (by
    intro h
    rw [h] at hm
    norm_num at hm)
  obtain ⟨q,a,hq,ha⟩ := P₀.degree hu (P₀.band A).center
  have hf := ha.fixed S hq (by linarith [P₀.window.tiny]) hψ
  obtain ⟨s,hs,rfl⟩ := orient S.dimension hq hf hy
  exact ⟨s • A.fields (offset N l),(sign_mode hu hs).1,(distance_sign _ _ _ _ hs).le.trans ha.close⟩


end Corner.ShellPerturb
