module
public import Resonant.FibreJet.Residual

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

lemma rhs_congr {T : ℕ → Profile} (he : ∀ i < j, S i = T i) (L : Drift P) :
    rhs L S j = rhs L T j := by
  have hn (k : ℕ) := trunc_congr (S := drs S k) (T := drs T k) (j := j)
    (fun i hi => congrArg (fun u => rd u k) (he i hi))
  have ha : ∀ i < j, dxs S i = dxs T i := fun i hi => congrArg tangent (he i hi)
  have hb : ∀ i < j, dxs (dxs S) i = dxs (dxs T) i := fun i hi => congrArg tangent (ha i hi)
  unfold rhs error parallel
  rw [trunc_congr he,hn,hn,trunc_congr ha,trunc_congr hb]

def Equation (v : Normal) (L : Drift P) : ℕ → (ℕ → Profile) → Profile → Prop
  | 0,_,Y => Y = lead v P
  | j+1,S,Y => ∀ p ∈ Sector P.I, act (lead v P) Y p = rhs L S (j+1) p

lemma build (L : Drift P) (hv : Calibrated v) (hf : TorusFamily P) :
    ∃ S : ℕ → Profile, (∀ i : ℕ, Growing P.I (1+(i:ℤ)) (S i)) ∧ ∀ i, Equation v L i S (S i) := by
  apply RefBuild.recursion (fun i : ℕ => Growing P.I (1+(i:ℤ))) (Equation v L)
  · rintro (_|i) S T he
    · rfl
    funext Y
    rw [Equation,Equation,rhs_congr he L]
  rintro (_|i) S hs
  · exact ⟨lead v P,by simpa using ShapeODE.leading hv hf,rfl⟩
  obtain ⟨Y,hy,he⟩ := periodic_solve hv hf (rhs_order (L := L) hf (j := i+1) (S := S) hs)
  exact ⟨Y,hy.mono (by omega),he⟩

lemma zeroth (hv : Calibrated v) (hf : TorusFamily P) (h₀ : S 0 = lead v P)
    (hp : p ∈ Sector P.I) (s : ℝ) : jet (error L S 1 1) 0 p s = 0 := by
  simp only [jet,iteratedDeriv_zero,error,Pi.mul_apply,Pi.sub_apply,trunc_zero,
    zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,drs,h₀]
  linear_combination base_eq hv hf hp s


structure Profiles (v : Normal) (L : Drift P) (S : ℕ → Profile) : Prop where
  data : ∀ i : ℕ, Growing P.I (1+(i:ℤ)) (S i)
  zero : S 0 = lead v P
  exact_jet : ∀ j, ∀ p ∈ Sector P.I, ∀ s, jet (error L S (j+1) (j+1)) j p s = 0

theorem profiles (L : Drift P) (hv : Calibrated v) (hf : TorusFamily P) :
    ∃ S, Profiles v L S := by
  obtain ⟨S,hs,he⟩ := build L hv hf
  have h₀ : S 0 = lead v P := he 0
  have hpre (j : ℕ) : Prefix P.I j S := fun _ _ => hs _
  refine ⟨S,hs,h₀,fun j p hp s => ?_⟩
  cases j with
  | zero => exact zeroth hv hf h₀ hp s
  | succ j => exact successor hf (hpre (j+1)) h₀ (he (j+1)) hp s

end Corner.FibreJet
