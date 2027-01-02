module
public import Resonant.AngularLimit.Modulus
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public noncomputable section
namespace Corner.AngularLimit
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}
open AngularCut
variable {L₀ R₀ R₁ r₀ r₁ T₀ E₀ : ℝ}
open AngularTest
variable {r₂ : ℝ} {seq : ℕ → ℝ → ℂ}

abbrev arc := Icc (0:ℝ) period
abbrev path := BoundedContinuousFunction arc ℂ

def restrict (hd : Circular d) : path :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => d x,(hd.smooth.continuous.comp continuous_subtype_val)⟩

def extend (g : path) : ℝ → ℂ := fun x => g (Set.projIcc 0 period positive.le x)

lemma continuous_extend (g : path) : Continuous (extend g) := g.continuous.comp continuous_projIcc

lemma equicont (Y : Set path)
    (he : ∀ g ∈ Y, ∀ x y : arc, dist (g x) (g y)^2 ≤ dist x y*A^2) :
    Equicontinuous (fun g : Y => (g.val : arc → ℂ)) := by
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  refine ⟨ε^2/(1+A^2),by positivity,fun x y hxy g => ?_⟩
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  have hb := (lt_div_iff₀ (by positivity : 0 < 1+A^2)).mp hxy
  exact (he _ g.2 x y).trans_lt (by linarith only [hb,dist_nonneg (x := x) (y := y)])

lemma compact (Y : Set path) (ha : a ∈ arc) (hz : ∀ g ∈ Y, g ⟨a,ha⟩ = 0)
    (he : ∀ g ∈ Y, ∀ x y : arc, dist (g x) (g y)^2 ≤ dist x y*A^2) :
    IsCompact (closure Y) := by
  refine BoundedContinuousFunction.arzela_ascoli
    (closedBall (0:ℂ) (Real.sqrt (period*A^2))) (isCompact_closedBall ..) Y ?_ (equicont Y he)
  intro g x hg
  have hx := he g hg x ⟨a,ha⟩
  rw [mem_closedBall]
  rw [hz g hg] at hx
  refine Real.le_sqrt_of_sq_le (hx.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg A)))
  change dist (x:ℝ) a ≤ period
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [x.2.1,x.2.2,ha.1,ha.2]

theorem extract (hs : ∀ n, Circular (seq n))
    (he : ∀ n, (∫ x in (0:ℝ)..period, ‖deriv (seq n) x‖^2) ≤ A^2)
    (ha : a ∈ arc) (hz : ∀ n, seq n a = 0) :
    ∃ (d : ℝ → ℂ) (σ : ℕ → ℕ), Continuous d ∧ StrictMono σ ∧
      TendstoUniformlyOn (seq ∘ σ) d atTop arc := by
  let V := fun n => restrict (hs n)
  have hc : IsCompact (closure (range V)) := by
    apply compact (A := A) _ ha
    · rintro _ ⟨n,rfl⟩
      exact hz n
    rintro _ ⟨n,rfl⟩ x y
    exact modulus (hs n) (he n) x.2 y.2
  obtain ⟨g,_,σ,hσ,ht⟩ := hc.tendsto_subseq (x := V) (fun n => subset_closure (mem_range_self _))
  refine ⟨extend g,σ,continuous_extend _,hσ,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn x hx
  rw [extend,projIcc_of_mem positive.le hx,dist_comm]
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (f := V (σ n)) (g := g) ⟨x,hx⟩) hn

end Corner.AngularLimit
