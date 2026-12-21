import ExcitationUpperBound.Fiber.ConfigurationPartitionAlgebra
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
noncomputable section
open MeasureTheory
open scoped Classical
namespace Spatial.Analysis
variable {X : Type*}

def configurationPartitionFirst (a b : X → ℝ) (x : X) : ℝ :=
  if (a x)^2+(b x)^2=1 then a x else 1

def configurationPartitionSecond (a b : X → ℝ) (x : X) : ℝ :=
  if (a x)^2+(b x)^2=1 then b x else 0

theorem configurationPartitionRepresentatives_identity (a b : X → ℝ) (x : X) :
    (configurationPartitionFirst a b x)^2+(configurationPartitionSecond a b x)^2=1 := by
  unfold configurationPartitionFirst configurationPartitionSecond
  split_ifs with h
  · exact h
  · norm_num

theorem configurationPartitionRepresentatives_bound (a b : X → ℝ) (x : X) :
    |configurationPartitionFirst a b x| ≤ 1 ∧ |configurationPartitionSecond a b x| ≤ 1 :=
  configuration_partition_component_bound _ _ (configurationPartitionRepresentatives_identity a b x)

theorem configurationPartitionRepresentatives_invariant (a b : X → ℝ) (T : X → X)
    (ha : ∀ x, a (T x)=a x) (hb : ∀ x, b (T x)=b x) (x : X) :
    configurationPartitionFirst a b (T x)=configurationPartitionFirst a b x ∧
    configurationPartitionSecond a b (T x)=configurationPartitionSecond a b x := by
  simp only [configurationPartitionFirst,configurationPartitionSecond,ha,hb,and_self]

variable [MeasurableSpace X]

theorem configurationPartitionRepresentatives_measurable (a b : X → ℝ)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (configurationPartitionFirst a b) ∧ Measurable (configurationPartitionSecond a b) := by
  have hs : MeasurableSet {x | (a x)^2+(b x)^2=1} :=
    measurableSet_eq_fun ((ha.pow_const 2).add (hb.pow_const 2)) measurable_const
  exact ⟨ha.ite hs measurable_const,hb.ite hs measurable_const⟩

theorem configurationPartitionRepresentatives_ae (a b : X → ℝ) (μ : Measure X)
    (h : ∀ᵐ x ∂μ, (a x)^2+(b x)^2=1) :
    configurationPartitionFirst a b =ᵐ[μ] a ∧ configurationPartitionSecond a b =ᵐ[μ] b := by
  constructor
  · filter_upwards [h] with x hx
    exact if_pos hx
  · filter_upwards [h] with x hx
    exact if_pos hx

end Spatial.Analysis
