module
public import Resonant.FibreJet.Recursion
public import Resonant.TorusJet.Odd

@[expose] public noncomputable section
namespace Corner.FibreJet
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
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor
open ShapeMetric (second radial_second)
open ShapeDefect (trunc_congr base_eq drs dxs Prefix qterm pterm q_order p_order)
open FibreShape (height Positive radial_height)
variable {l : ℕ}
variable {L : Drift P}

lemma two (L : Drift P) (S : ℕ → Profile) (p : Plane) (s : ℝ) :
    error L S 2 2 p s =
      TorusJet.residual (S 0 p) (S 1 p) s (pull P (P.qjet 1) p.1 p.2)
        (pull P (P.qjet 2) p.1 p.2) (pull P (P.pjet 0) p.1 p.2)
        (pull P (P.pjet 1) p.1 p.2) (radialPath L.H p s) (parallel L S 2 p s) := by
  funext h
  norm_num [error,TorusJet.residual,radialPath,trunc_at,Finset.sum_range_succ,
    drs,rd,qterm,pterm,Nat.factorial]
  ring

lemma Profiles.first (hs : Profiles v L S) (hf : TorusFamily P) (hp : p ∈ Sector P.I) (s : ℝ) :
    Corner.A (scaled v.lower (ShapeODE.scale P p)) (S 1 p) s =
      s^3 * pull P (P.qjet 1) p.1 p.2 * pull P (P.qjet 2) p.1 p.2 + 0 +
        L.H p 0 * deriv (scaled v.lower (ShapeODE.scale P p)) s := by
  have ht : Prefix P.I 2 S := fun i _ => hs.data i
  have h₁ := ((L.regH.path hf.1).reg p hp s).differentiableAt (by simp)
  have h₂ := ((parallel_order (L := L) hf ht).reg p hp s).differentiableAt (by simp)
  have he := hs.exact_jet 1 p hp s
  rw [jet,iteratedDeriv_one,two,TorusJet.coefficient _ _ _ _ _ _ _ h₁ h₂,hs.zero,
    (ShapeAngle.data hf hp.1 p.2).2.2] at he
  change _ - radialPath L.H p s 0 * deriv _ _ = 0 at he
  simp only [radialPath,zero_mul] at he
  change Corner.A (lead v P p) (S 1 p) s = _ + L.H p 0 * deriv (lead v P p) s
  linarith only [he]

theorem Profiles.odd (hs : Profiles v L S) (hv : Calibrated v) (hf : TorusFamily P)
    (hp : p ∈ Sector P.I) : Function.Odd (S 1 p) := by
  have hb := (hs.data 1).both.bound
  exact TorusJet.odd_source hv ((positive_scale hf).2 p hp)
    (hb.reg.slice hp) (hb.growth hp) (hs.first hf hp)

end Corner.FibreJet
