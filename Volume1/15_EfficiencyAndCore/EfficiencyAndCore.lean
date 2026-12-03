/-
Copyright (c) 2026 KrepsFoundations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: KrepsFoundations contributors
-/
import EfficiencyAndCore.ConsumerDemand.Prerequisites
import EfficiencyAndCore.ConsumerDemand.BudgetSets
import EfficiencyAndCore.ConsumerChoice.Commodities
import EfficiencyAndCore.ConsumerChoice.WalrasianBudget
import EfficiencyAndCore.ConsumerChoice.DemandBasics
import EfficiencyAndCore.PreferenceProperties.Basic
import EfficiencyAndCore.ClassicalDemand.Basic
import EfficiencyAndCore.Averaging
import EfficiencyAndCore.GeneralEquilibrium.Basic
import EfficiencyAndCore.Welfare
import EfficiencyAndCore.QuasiEquilibrium
import EfficiencyAndCore.Core
import EfficiencyAndCore.Replicas
import EfficiencyAndCore.SeparationSupport
import EfficiencyAndCore.ReplicaRounding
import EfficiencyAndCore.WelfareSupport
import EfficiencyAndCore.CoreSeparation
import EfficiencyAndCore.CoreConvergence
import EfficiencyAndCore.DebreuScarf
import EfficiencyAndCore.BlockingExercises
import EfficiencyAndCore.CoverGeometry
import EfficiencyAndCore.DifferentialPrerequisites
import EfficiencyAndCore.Redistribution
import EfficiencyAndCore.DifferentialCore
import EfficiencyAndCore.QuasiOnlyExample
import EfficiencyAndCore.EdgeworthCore
import EfficiencyAndCore.Lindahl
import EfficiencyAndCore.LogSupport
import EfficiencyAndCore.ExternalityBasic
import EfficiencyAndCore.LogPlanner
import EfficiencyAndCore.UtilitySeparation
import EfficiencyAndCore.ExternalityFrontier
import EfficiencyAndCore.ExternalityLindahl
import EfficiencyAndCore.ExternalityOrdinary
import EfficiencyAndCore.SatiationExample
import EfficiencyAndCore.WelfareExercises

/-!
# General equilibrium, efficiency and the core

An audited partial development of Kreps I Chapter 15. See `docs/source-map.md` for scope.
-/
